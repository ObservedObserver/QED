#!/usr/bin/env node
// Thin launcher so that `npx qed-agents <command>` works: the CLI itself is the
// stdlib-only Python package in ../src/qed.
const { spawn } = require("node:child_process");
const path = require("node:path");

if (process.platform === "win32") {
  console.error("qed: QED supports macOS and Linux. On Windows, run inside WSL2.");
  process.exit(2);
}

const root = path.resolve(__dirname, "..");
const python = process.env.QED_PYTHON || "python3";
const env = {
  ...process.env,
  PYTHONPATH: [path.join(root, "src"), process.env.PYTHONPATH].filter(Boolean).join(path.delimiter),
  PYTHONDONTWRITEBYTECODE: "1",
};
const signalExitCodes = { SIGINT: 130, SIGTERM: 143, SIGHUP: 129 };
const child = spawn(python, ["-m", "qed", ...process.argv.slice(2)], { stdio: "inherit", env });
for (const signal of Object.keys(signalExitCodes)) {
  process.on(signal, () => {
    // The terminal already sends SIGINT to the whole foreground process group.
    if (signal !== "SIGINT" || !process.stdin.isTTY) child.kill(signal);
  });
}
child.on("error", (error) => {
  console.error(`qed: could not run ${python}: ${error.message}. Install python3 (>= 3.9) or set QED_PYTHON.`);
  process.exitCode = 2;
});
child.on("exit", (code, signal) => {
  process.exitCode = signal ? (signalExitCodes[signal] || 1) : code;
});

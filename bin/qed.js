#!/usr/bin/env node
// Thin launcher so that `npx qed-agents <command>` works: the CLI itself is the
// stdlib-only Python package in ../src/qed.
const { spawnSync } = require("node:child_process");
const path = require("node:path");

const root = path.resolve(__dirname, "..");
const python = process.env.QED_PYTHON || "python3";
const env = {
  ...process.env,
  PYTHONPATH: [path.join(root, "src"), process.env.PYTHONPATH].filter(Boolean).join(path.delimiter),
  PYTHONDONTWRITEBYTECODE: "1",
};
const result = spawnSync(python, ["-m", "qed", ...process.argv.slice(2)], { stdio: "inherit", env });
if (result.error) {
  console.error(`qed: could not run ${python} (Python >= 3.9 is required): ${result.error.message}`);
  process.exit(2);
}
process.exit(result.status === null ? 1 : result.status);

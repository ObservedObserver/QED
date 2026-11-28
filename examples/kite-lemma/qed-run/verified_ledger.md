# Verified ledger

Only `qed ledger add` writes to this file. Every entry below compiled in a clean
build and passed the zero-cheating audit (no `sorryAx`, standard axioms only) at
the recorded statement fingerprint. Provers may use these lemmas without
re-proving them: `import` the listed module.

Anything not listed here is a conjecture, however convincing its prose.

## Excluded (dead ends established by a counterexample)

- **False:** (b) holds for r in (1/2, 1) — counterexample `{"r": "51/100", "X": "0", "Y": "29/30", "X+Y": "29/30", "bound": "47/49"}` (`falsify/004-b-variant-r-in-1-2-1.json`)
- **False:** (b) holds with the smaller constant 2 - 2r — counterexample `{"r": "1/24", "X": "14/15", "Y": "1", "X+Y": "29/15", "bound": "23/12"}` (`falsify/007-b-variant-constant-2-2r.json`)
- **False:** (b) holds with a non-strict hypothesis (max >= r) — counterexample `{"r": "1/24", "X": "1", "Y": "22/23", "X+Y": "45/23", "bound": "45/23"}` (`falsify/008-b-variant-non-strict-hypothesis.json`)
- **False:** (b) holds when X, Y may exceed 1 — counterexample `{"r": "1/20", "X": "-1/20", "Y": "2", "X+Y": "39/20", "bound": "37/19"}` (`falsify/009-b-variant-x-y-outside-0-1.json`)
- **False:** One-sided best-response mixing reaches an s-equilibrium from the triangle r1 + r2 <= 2s — counterexample `{"R": [["0", "1/12"], ["1/4", "0"]], "C": [["11/12", "2/3"], ["1", "2/3"]], "x": ["1", "0"], "y": ["1/4", "3/4"], "s": "1/10", "regrets": ["0", "3/16"], "level": "one-sided"}` (`falsify/015-a-variant-triangle-one-sided-exact.json`)
- **False:** One-sided best-response mixing works for payoffs in [0, 2] — counterexample `{"R": [["17/12", "7/6"], ["7/6", "1/2"], ["23/12", "19/12"]], "C": [["7/6", "13/12"], ["11/12", "1/2"], ["2", "1/4"]], "x": ["1", "0", "0"], "y": ["0", "1"], "s": "1/3", "regrets": ["5/12", "1/12"], "level": "one-sided"}` (`falsify/018-a-variant-payoffs-in-0-2-one-sided-exact.json`)
- **False:** kiteWitness is an s-equilibrium when the kite inequality (1-s)*r1 + s*r2 <= s is dropped — counterexample `{"R": [["0", "0"], ["1/2", "0"]], "C": [["0", "0"], ["0", "1"]], "x": ["1", "0"], "y": ["1", "0"], "s": "1/4", "regrets_before": ["1/2", "0"], "case": "row", "regrets_after": ["1/4", "1/2"]}` (`falsify/030-r1-b-verifier-kitewitness-without-kite-h.json`)

## Verified lemmas

### `Research.welfareHyp_sum`

r<=1/2, X,Y<=1, WelfareHyp r X Y => r < (1-r)*((1-X)+(1-Y))

- Import: `import Research.WelfareCap`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:d4749e24bb0b303422bddf5c3158c1375569840d79b35382ead78ec38d13d8da`
- Verified: 2026-11-28T03:57:01-0800

```lean
∀ (r X Y : ℝ), r ≤ 1 / 2 → X ≤ 1 → Y ≤ 1 → Research.WelfareHyp r X Y → r < (1 - r) * (1 - X + (1 - Y))
```

### `Research.welfare_cap_of_le_half`

welfare cap X+Y < 2 - r/(1-r) needing only r<=1/2, X<=1, Y<=1

- Import: `import Research.WelfareCap`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:19cfa80a36910de09396225d2f5835ad7a084f056734b88b2df60494842f653b`
- Verified: 2026-11-28T03:59:00-0800

```lean
∀ (r X Y : ℝ), r ≤ 1 / 2 → X ≤ 1 → Y ≤ 1 → Research.WelfareHyp r X Y → X + Y < 2 - r / (1 - r)
```

### `Research.welfareHyp_witness`

r<1, d>0 => WelfareHyp r (1 - r/(1-r) - d) 1

- Import: `import Research.WelfareCap`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:0e900b9f2ee0ad1904dd01796234d44cd537c612d1a4af977fd83c5abd84469e`
- Verified: 2026-11-28T04:01:13-0800

```lean
∀ (r δ : ℝ), r < 1 → 0 < δ → Research.WelfareHyp r (1 - r / (1 - r) - δ) 1
```

### `Research.kite_row_mix`

row regret > s and (1-s)f1+s f2<=s: (s/f1)x+(1-s/f1)xh with xh any mixed best response gives an s-NE; R arbitrary, C in [0,1]

- Import: `import Research.Kite`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:f8a4a4150a0db99697625a130fd3f9b6fb99ca559d9f4adef61897b663939d53`
- Verified: 2026-11-28T04:02:30-0800

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix C →
    ∀ {s : ℝ},
      0 < s →
        ∀ {x : ι → ℝ} {y : κ → ℝ},
          Research.IsMixed x →
            Research.IsMixed y →
              ∀ {xh : ι → ℝ},
                Research.IsMixed xh →
                  (∀ (i : ι), Research.mulVecAt R y i ≤ Research.bilin xh R y) →
                    s < Research.f1 R x y →
                      (1 - s) * Research.f1 R x y + s * Research.f2 C x y ≤ s →
                        Research.IsApproxNash R C s (Research.mixv (s / Research.f1 R x y) x xh) y
```

### `Research.welfare_cap_sharp_witness`

explicit sharpness witness X = 1 - r/(1-r) - min(eps/2, 1 - r/(1-r)), Y = 1

- Import: `import Research.WelfareCap`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:0ff60fb63cd10c8c25e98fff09ae37b818d8ddb9969e32c12771e136ff7f5b4d`
- Verified: 2026-11-28T04:03:38-0800

```lean
∀ (r : ℝ),
  0 < r →
    r < 1 / 2 →
      ∀ (ε : ℝ),
        0 < ε →
          0 ≤ 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ∧
            1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ≤ 1 ∧
              Research.WelfareHyp r (1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r))) 1 ∧
                2 - r / (1 - r) - ε < 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) + 1
```

### `Research.one_sub_div_pos`

0<r<1/2 => 0 < 1 - r/(1-r)

- Import: `import Research.WelfareCap`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:449afff8bc6ae849330315d83da91a819e5d8c6dcdbb0b9e0176e881accacf1c`
- Verified: 2026-11-28T04:04:29-0800

```lean
∀ (r : ℝ), 0 < r → r < 1 / 2 → 0 < 1 - r / (1 - r)
```

### `Research.kite_mixing_explicit`

explicit witness kiteWitness R C s x y is an s-NE when the regret pair is in K_s (s>0, no s<1/2)

- Import: `import Research.Kite`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:d3f137bc5a806f977b1d9b53b4f0958f5c9c39706589decd56c2d61bd9556b8a`
- Verified: 2026-11-28T04:06:16-0800

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    Research.IsPayoffMatrix C →
      ∀ (s : ℝ),
        0 < s →
          ∀ (x : ι → ℝ) (y : κ → ℝ),
            Research.IsMixed x →
              Research.IsMixed y →
                Research.InKite s (Research.f1 R x y) (Research.f2 C x y) →
                  Research.IsApproxNash R C s (Research.kiteWitness R C s x y).1 (Research.kiteWitness R C s x y).2
```

### `Research.kite_col_mix`

mirror of kite_row_mix for the column player; C arbitrary, R in [0,1]

- Import: `import Research.Kite`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:372cea82bdbddd5ea8fda2ea7ab3575cd04bcdbac5fd5be1a5feea8691483799`
- Verified: 2026-11-28T04:07:03-0800

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    ∀ {s : ℝ},
      0 < s →
        ∀ {x : ι → ℝ} {y : κ → ℝ},
          Research.IsMixed x →
            Research.IsMixed y →
              ∀ {yh : κ → ℝ},
                Research.IsMixed yh →
                  (∀ (j : κ), Research.vecMulAt x C j ≤ Research.bilin x C yh) →
                    s < Research.f2 C x y →
                      s * Research.f1 R x y + (1 - s) * Research.f2 C x y ≤ s →
                        Research.IsApproxNash R C s x (Research.mixv (s / Research.f2 C x y) y yh)
```

### `Research.kite_scalar`

0<s<r1 and (1-s)r1+s r2<=s imply s/r1*r2+(1-s/r1)<=s

- Import: `import Research.Kite`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:fce4adbb83a27551fbb6aff4104e130fe6e3f9cbc609f96d5ef517c27d873f01`
- Verified: 2026-11-28T04:08:09-0800

```lean
∀ {s r1 r2 : ℝ}, 0 < s → s < r1 → (1 - s) * r1 + s * r2 ≤ s → s / r1 * r2 + (1 - s / r1) ≤ s
```

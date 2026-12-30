#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Lists every constant of the Lean files here that rests on an axiom.
# Run it where their .olean files are (STATUS.md, "To check again").
{ printf 'import Lean\nimport CodecCanon\nimport KyqCodec\nimport KyqModel\nimport KyqMeasure\nimport KyqProfile\n%s\n' "$1"; cat <<'E'
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut bad := 0
  for m in [`CodecCanon, `KyqCodec, `KyqModel, `KyqMeasure, `KyqProfile] do
    match env.getModuleIdx? m with
    | none => throwError "no module"
    | some idx =>
      for nm in env.header.moduleData[idx.toNat]!.constNames do
        let axs ← Lean.collectAxioms nm
        n := n + 1
        unless axs.isEmpty do
          bad := bad + 1
          logInfo m!"AXIOM {nm}: {axs.toList}"
  for (nm, _) in env.constants.map₂.toList do
    if nm == `planted then logInfo m!"AXIOM planted: {(← Lean.collectAxioms nm).toList}"
  logInfo m!"audited {n} constants, {bad} with axioms"
E
} > Aud.lean; LEAN_PATH=. lean Aud.lean

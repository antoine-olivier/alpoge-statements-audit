#!/usr/bin/env python3
"""Standalone stdlib-only verifier for all packaged audit artifacts."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main() -> int:
    manifest_path = ROOT / "SHA256SUMS.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    ok_hashes = 0
    for rel, meta in manifest["files"].items():
        p = ROOT / rel
        if not p.exists():
            print(f"FAIL missing file: {rel}")
            return 1
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        if digest != meta["sha256"]:
            print(f"FAIL sha256 mismatch: {rel}")
            return 1
        ok_hashes += 1
    assert ok_hashes == manifest["file_count"] == len(manifest["files"]), "Manifest file_count mismatch"
    print(f"PASS SHA256SUMS: {ok_hashes}/{manifest['file_count']} files verified")

    # Verify Lean axiom logs contain zero sorryAx / extra axioms
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    log_dir = ROOT / "logs"
    axiom_theorems = 0
    for log_file in sorted(log_dir.glob("*.log")):
        text = log_file.read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text, re.S):
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            if not axs.issubset(allowed):
                print(f"FAIL non-standard axiom in {log_file.name} ({thm}): {axs}")
                return 1
            axiom_theorems += 1
    assert axiom_theorems == 50, f"Expected 50 axiom-checked theorems, got {axiom_theorems}"
    print(f"PASS Lean axiom logs: {axiom_theorems} theorems depend only on standard axioms")

    # Verify Day-0 v2 lock schema
    lock_path = ROOT / "locks" / "DAY0_LOCK_V2_ALPOGE41.json"
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    assert lock["file_count"] == 41 and lock["declaration_count"] >= 1100
    print(f"PASS Day-0 lock: {lock['file_count']} files, {lock['declaration_count']} declarations, sha256={lock['corpus_alpha_sha256'][:16]}...")

    # Verify Skolem summary
    skolem_sum = json.loads((ROOT / "skolem" / "skolem_summary.json").read_text(encoding="utf-8"))
    ver = skolem_sum["verification_independante"]
    assert ver["enregistrements_verifies"] == 11001 and ver["faux_certificats"] == 0
    print(f"PASS Skolem benchmark: {ver['acceptes']}/{ver['enregistrements_verifies']} verified, 0 false certificates")

    # Verify 41-file audit summary when present
    audit_sum_path = ROOT / "audit" / "audit_41_summary.json"
    if audit_sum_path.exists():
        asum = json.loads(audit_sum_path.read_text(encoding="utf-8"))
        assert asum.get("compile", {}).get("ok_files") == 41
        print(f"PASS 41-file audit summary: {asum['compile']['ok_files']}/41 offline compile, files_covered={asum.get('usr01', {}).get('files_covered')}")

    # Verify suspects-lean verification verdicts when present
    suspects_json = ROOT / "audit" / "suspects_verdict.json"
    if suspects_json.exists():
        srec = json.loads(suspects_json.read_text(encoding="utf-8"))
        assert len(srec.get("points", [])) == 3
        print(f"PASS Suspects Lean verdicts: {len(srec['points'])}/3 edge cases recorded")

    # Verify Euler 3D audit receipt + kernel axiom & leanchecker logs
    euler_json = ROOT / "euler" / "euler-audit-receipt.json"
    if euler_json.exists():
        erec = json.loads(euler_json.read_text(encoding="utf-8"))
        assert erec.get("predicate") == "3/3"
        assert erec.get("build", {}).get("lake_exit") == 0
        assert erec.get("axioms", {}).get("exit") == 0
        assert erec.get("leanchecker", {}).get("exit") == 0
        print(f"PASS Euler receipt: predicate={erec['predicate']}, jobs={erec['build']['jobs']}")
    euler_ax = ROOT / "euler" / "euler_axioms.log"
    euler_lc = ROOT / "euler" / "euler_leanchecker.log"
    if euler_ax.exists() and euler_lc.exists():
        ax_txt = euler_ax.read_text(encoding="utf-8", errors="replace")
        lc_txt = euler_lc.read_text(encoding="utf-8", errors="replace")
        assert "'TorusEuler.theorem11' depends on axioms: [propext, Classical.choice, Quot.sound]" in ax_txt
        assert "axioms_exit=0" in ax_txt
        assert "leanchecker_exit=0" in lc_txt
        print("PASS Euler 3D kernel: TorusEuler.theorem11 standard axioms only + leanchecker --fresh exit=0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

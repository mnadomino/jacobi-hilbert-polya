import Lean
import OpenAIComparisonConcrete

open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis
open HilbertPolya.OpenAIComparison

#print axioms Primes.primeTarget
#print axioms hasDigitPrimes
#print axioms identification_from_upstream_comparison

set_option maxHeartbeats 0 in
run_cmd do
  let some path ← IO.getEnv "HP_GRAPH" | throwError "Missing output path"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  let roots := [``Primes.primeTarget, ``hasDigitPrimes, ``identification_from_upstream_comparison]
  let checked := env.checked.get
  let mut pending := roots
  let mut seen : NameSet := {}
  for n in roots do
    out.putStrLn (Json.compress (Json.arr #[toJson "root", toJson n.toString]))
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := checked.find? n | throwError "missing kernel declaration {n}"
    let some idx := env.getModuleIdxFor? n | throwError "no module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    let deps := info.getUsedConstantsAsSet.toArray.qsort Name.lt
    out.putStrLn (Json.compress (Json.arr #[toJson mod.toString, toJson n.toString,
      toJson (deps.map Name.toString)]))
    for d in deps do
      unless seen.contains d do pending := d :: pending

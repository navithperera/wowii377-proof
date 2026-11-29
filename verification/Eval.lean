import WOWII377
open G377

/-- all parent arrays `[par 1, …, par (n-1)]` with `par v < v` -/
def allPars : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[]]
  | k + 1 => (allPars k).flatMap (fun l => (List.range k).map (fun p => l ++ [p]))

def parOf (l : List Nat) (v : Nat) : Nat := if v = 0 then 0 else l.getD (v - 1) 0

def tdsMask (n : Nat) (par : Nat → Nat) (m : Nat) : Bool :=
  (List.range n).all (fun v => (List.range n).any (fun u => decide (Adj n par v u) && m.testBit u))

def gammaT (n : Nat) (par : Nat → Nat) : Nat :=
  ((List.range (2 ^ n)).filter (tdsMask n par)).foldl (fun a m => min a ((List.range n).countP m.testBit)) n

def row (n : Nat) (l : List Nat) : String :=
  let par := parOf l
  s!"{n} {l} {C n (IsI n par)} {upperMedian n par} {gammaT n par}"

#eval do
  for n in [3, 4, 5, 6, 7, 8] do
    for l in allPars n do
      IO.println (row n l)

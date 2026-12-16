import LinkLayer.Effect.MarkFree.Base

/-! # The ARP table, which bare IP does not read

`withTable rows used hint s` is the Link `s` with that ARP table. For a translated function `f`, `fN` is `f` with
an empty table in what it returns. Each lemma says `f (withTable … s) = fN (withTable empty s) >>= (put the table back)`:
the function does not read the table and returns the one it got. The method and most of the text are those
of `PollNetTraceReceiveLimitTimersBase.lean` and its companions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ArpTable

/-- The Link `s` with the ARP table `rows`, its used count and its hint. -/
def withTable {M A N O N6 R6 D6 Ow OU : Type} (rows : N) (used : Usize) (hint : NeighbourHint)
    (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { s with neighbours := rows, neighbours_used := used, neighbour_hint := hint }

/-- A pair whose second part is a Link: the table on that Link. -/
def tableSnd {M A N O N6 R6 D6 Ow OU : Type} {α : Type} (rows : N) (used : Usize) (hint : NeighbourHint)
    (p : α × Link M A N O N6 R6 D6 Ow OU) : α × Link M A N O N6 R6 D6 Ow OU :=
  (p.1, withTable rows used hint p.2)

/-- The ARP table, its count and its hint in a row. -/
def tableRow {M A N O N6 R6 D6 Ow OU : Type} (rows : N) (used : Usize) (hint : NeighbourHint) (t : Row M A N O N6 R6 D6 Ow OU) : Row M A N O N6 R6 D6 Ow OU :=
  let (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, _, _, _, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral) := t
  (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, rows, used, hint, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral)

/-- Close `f (Link.mk …) … = fN (Link.mk … an empty table …) … >>= …` after unfolding
`f` and `fN`, with the callees' table lemmas `ls`: both sides are put in
the same form, then compared bind by bind and branch by branch. -/
macro "table_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, ite_bind, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte, *]))))

/-- `table_free` for a large body: no `if` is pushed into the binds after it
(which would copy what follows into both branches); an `if` that ends a
body is compared branch by branch. -/
macro "table_free_lite" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_bind_congr (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withTable, tableSnd, tableRow, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte, *]))))

end StackGlue.Poll.ArpTable

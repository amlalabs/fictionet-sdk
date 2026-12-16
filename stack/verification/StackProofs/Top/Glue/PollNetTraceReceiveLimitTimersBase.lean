import LinkLayer.Effect.MarkFree.Base

/-! # The receive limit, which the timers do not read

`withLimit d s` is the link `s` with the receive limit `d`. For a translated
function `f`, `fN` is `f` with the receive limit zero in what it returns. Each
lemma of the companion files says `f (withLimit d s) = fN (withLimit 0 s) >>= (limit d)`:
the function does not read the receive limit, and returns the one it got. The
lemmas are stated on `Link.mk` and for any memory, so that each rewrites its
calls in its callers. They follow `LinkLayer/Effect/MarkFree`, whose rows and
comparison lemmas they use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- The link `s` with the receive limit `d`. -/
def withLimit {M A N O N6 R6 D6 Ow OU : Type} (d : Usize) (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { s with receive_limit := d }

/-- A pair whose second part is a link: the receive limit `d` on that link. -/
def limitSnd {M A N O N6 R6 D6 Ow OU : Type} {α : Type} (d : Usize) (p : α × Link M A N O N6 R6 D6 Ow OU) : α × Link M A N O N6 R6 D6 Ow OU :=
  (p.1, withLimit d p.2)

/-- The receive limit `d` in a row. -/
def limitRow {M A N O N6 R6 D6 Ow OU : Type} (d : Usize) (t : Row M A N O N6 R6 D6 Ow OU) : Row M A N O N6 R6 D6 Ow OU :=
  let (medium, _, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, hint, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral) := t
  (medium, d, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, hint, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral)

/-- The receive limit `d` in a 52-field row. -/
def limitRow49 {M A N O N6 R6 D6 Ow OU : Type} (d : Usize) (t : Row49 M A N O N6 R6 D6 Ow OU) : Row49 M A N O N6 R6 D6 Ow OU :=
  let (medium, _, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, hint, keepMs,
      unreachableMs, resolutionSerial,
      own, ownLen, cache, routers, retransmitMs, reachableMs, reachableUntil, routerNext,
      generation, solicitationCount, solicitationSent, solicitationDue, reachableRandom,
      solicitationRandom, nsUnheld, routerReport, routerReportLen, destinations, enabled,
      reachableBase, nextReport, reportDue, routerDue, cacheUsed,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral) := t
  (medium, d, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, hint, keepMs,
      unreachableMs, resolutionSerial,
      own, ownLen, cache, routers, retransmitMs, reachableMs, reachableUntil, routerNext,
      generation, solicitationCount, solicitationSent, solicitationDue, reachableRandom,
      solicitationRandom, nsUnheld, routerReport, routerReportLen, destinations, enabled,
      reachableBase, nextReport, reportDue, routerDue, cacheUsed,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral)

/-- Close `f (Link.mk … d …) … = fN (Link.mk … 0 …) … >>= …` after unfolding
`f` and `fN`, with the callees' receive limit lemmas `ls`: both sides are put in
the same form, then compared bind by bind and branch by branch. -/
macro "limit_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, ite_bind, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte, *]))))

/-- `limit_free` for a large body: no `if` is pushed into the binds after it
(which would copy what follows into both branches); an `if` that ends a
body is compared branch by branch. -/
macro "limit_free_lite" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_bind_congr (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withLimit, limitSnd, limitRow, limitRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte, *]))))

end StackGlue.Poll.ReceiveLimit

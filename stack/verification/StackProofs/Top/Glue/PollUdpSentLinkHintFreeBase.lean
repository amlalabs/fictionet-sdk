import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.Discovery.Apply6

/-! Core `neighbour_hint`-independence helpers for ND discovery timers,
`apply6`, `expire_anycast_owed`, and `next_due`. Feeds
`PollUdpSentLinkHintFree`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkMarkFree (Row Row49 ite_bind ite_congr' ite_bind_congr uncurry_eta bind_congr')

set_option autoImplicit false

namespace StackGlue.Poll.LinkHintFree

section Base

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- Replace the cached ARP `neighbour_hint` field of a link. -/
def withHint (h : NeighbourHint) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU :=
  { s with neighbour_hint := h }

/-- Replace `neighbour_hint` in the second component of a pair. -/
def hintSnd {α : Type} (h : NeighbourHint) (p : α × Link M A N O N6 R6 D6 Ow OU) :
    α × Link M A N O N6 R6 D6 Ow OU :=
  (p.1, withHint h p.2)

/-- Replace `neighbour_hint` (position 11) in the 29-field loop row. -/
def hintRow (h : NeighbourHint) (t : Row M A N O N6 R6 D6 Ow OU) :
    Row M A N O N6 R6 D6 Ow OU :=
  let (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, _, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral) := t
  (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, h, keepMs,
      unreachableMs, resolutionSerial, nd,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral)

/-- Replace `neighbour_hint` (position 11) in the 52-field `timers_loop0` row. -/
def hintRow49 (h : NeighbourHint) (t : Row49 M A N O N6 R6 D6 Ow OU) :
    Row49 M A N O N6 R6 D6 Ow OU :=
  let (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, _, keepMs,
      unreachableMs, resolutionSerial,
      own, ownLen, cache, routers, retransmitMs, reachableMs, reachableUntil, routerNext,
      generation, solicitationCount, solicitationSent, solicitationDue, reachableRandom,
      solicitationRandom, nsUnheld, routerReport, routerReportLen, destinations, enabled,
      reachableBase, nextReport, reportDue, routerDue, cacheUsed,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral) := t
  (medium, receiveLimit, deviceMtu, address, addresses, addressesLen, broadcasts,
      broadcastsCapacity, broadcastsLen, neighbours, neighboursUsed, h, keepMs,
      unreachableMs, resolutionSerial,
      own, ownLen, cache, routers, retransmitMs, reachableMs, reachableUntil, routerNext,
      generation, solicitationCount, solicitationSent, solicitationDue, reachableRandom,
      solicitationRandom, nsUnheld, routerReport, routerReportLen, destinations, enabled,
      reachableBase, nextReport, reportDue, routerDue, cacheUsed,
      owed, owedStart, owedLen, owedUp, owedUpStart, owedUpLen, upwardNotices,
      now, due, arpDue, deferred, lastDeferral, priorDeferral)

macro "hint_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, ite_bind, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta,
         bind_tc_eq, Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte, *]))))

macro "hint_free_lite" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte])
    | (refine ite_bind_congr (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withHint, hintSnd, hintRow, hintRow49, uncurry_eta,
         bind_tc_eq, Std.bind_assoc, Std.bind_ok, ↓reduceIte, *]))))

abbrev EHint : NeighbourHint := NeighbourHint.EMPTY

def upCapacityH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :=
  Link.up_capacity mem s
def neighboursLenH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :=
  Link.neighbours_len mem s
def deferredBeforeH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :=
  Link.deferred_before mem s now
def claimOfH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (addr : U128) (sol : nd.Solicit) :=
  discovery.Link.claim_of mem s addr sol
def nsReadyAtH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (w : When) :=
  discovery.Link.ns_ready_at mem s w
def nsReadyH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (w : When) (now : U64) :=
  discovery.Link.ns_ready mem s w now
def readyAtH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (i : Usize) :=
  Link.ready_at mem s i
def queueUpH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (u : OwedUp) (cap : Usize) :=
  Link.queue_up mem s u cap >>= fun p => ok (hintSnd EHint p)
def oweUpH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (u : OwedUp) :=
  Link.owe_up mem s u >>= fun r => ok (hintSnd EHint r)
def scheduleH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (t : U64) :=
  Link.schedule mem s t >>= fun r => ok (withHint EHint r)
def noteNsEvictedH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (w : nd.Neighbour6) :=
  discovery.Link.note_ns_evicted mem s w >>= fun r => ok (withHint EHint r)
def passRouterH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (r : U128) :=
  discovery.Link.pass_router mem s r >>= fun x => ok (withHint EHint x)
def removeRouterH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (r : U128) :=
  discovery.Link.remove_router mem s r >>= fun x => ok (withHint EHint x)
def giveUpPlaceH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (ev : nd.Neighbour6) :=
  discovery.Link.give_up_place mem s ev >>= fun x => ok (hintSnd EHint x)
def dropOwedNaToLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (d : U128) (sz k : Usize) :=
  discovery.Link.drop_owed_na_to_loop mem s d sz k >>= fun r => ok (hintRow EHint r)
def dropOwedNaToH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (d : U128) :=
  discovery.Link.drop_owed_na_to mem s d >>= fun r => ok (withHint EHint r)
def resolveOwedNaLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (d : U128) (lk : Array U8 6#usize) (sz k : Usize) :=
  discovery.Link.resolve_owed_na_loop mem s now d lk sz k >>= fun r => ok (hintRow EHint r)
def resolveOwedNaH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (d : U128) (en : nd.Entry) :=
  discovery.Link.resolve_owed_na mem s now d en >>= fun r => ok (withHint EHint r)
def failResolution6H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (a : U128) :=
  discovery.Link.fail_resolution6 mem s now a >>= fun r => ok (withHint EHint r)
def finishApply6H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (a : Usize) (p : nd.Neighbour6) :=
  discovery.Link.finish_apply6 mem s now a p >>= fun r => ok (withHint EHint r)
def apply6H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (a : U128) (af : Option nd.Entry) (ac : nd.Actions) (c : discovery.Confirmed) :=
  discovery.Link.apply6 mem s now a af ac c >>= fun r => ok (withHint EHint r)
def dadTimerH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (i : Usize) :=
  discovery.Link.dad_timer mem s now i >>= fun r => ok (withHint EHint r)
def neighbourTimerH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (n : nd.Neighbour6) :=
  discovery.Link.neighbour_timer mem s now n >>= fun r => ok (withHint EHint r)
def expireAnycastOwedLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (sz k : Usize) :=
  discovery.Link.expire_anycast_owed_loop mem s now sz k >>= fun r => ok (hintRow EHint r)
def expireAnycastOwedH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :=
  discovery.Link.expire_anycast_owed mem s now >>= fun r => ok (withHint EHint r)
def nextDueLoop1H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x12 : U64) (x13 : U64) (x14 : U64) (x15 : O) (x16 : Usize) (x17 : N6) (x18 : R6) (x19 : U64) (x20 : U64) (x21 : U64) (x22 : U8) (x23 : U32) (x24 : U8) (x25 : U8) (x26 : U64) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x29 : U64) (x30 : U128) (x31 : Usize) (x32 : D6) (x33 : nd.Enabled) (x34 : U64) (x35 : U64) (x36 : When) (x37 : unheld.Unheld) (x38 : Usize) (x39 : Ow) (x40 : Usize) (x41 : Usize) (x42 : OU) (x43 : Usize) (x44 : Usize) (x45 : Usize) (x46 : U64) (x47 : U64) (x48 : U64) (x49 : When) (x50 : When) (x51 : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) :=
  discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 EHint x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place
def nextDueH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.next_due mem s

theorem upCapacity_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 :
    Link.up_capacity mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) =
    upCapacityH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) := by
  unfold upCapacityH; hint_free [Link.up_capacity]

theorem neighboursLen_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 :
    Link.neighbours_len mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) =
    neighboursLenH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) := by
  unfold neighboursLenH; hint_free [Link.neighbours_len]

theorem deferredBefore_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now :
    Link.deferred_before mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now =
    deferredBeforeH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now := by
  unfold deferredBeforeH; hint_free [Link.deferred_before]

theorem claimOf_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 addr sol :
    discovery.Link.claim_of mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) addr sol =
    claimOfH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) addr sol := by
  unfold claimOfH; hint_free [discovery.Link.claim_of]

theorem nsReadyAt_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 w :
    discovery.Link.ns_ready_at mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w =
    nsReadyAtH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w := by
  unfold nsReadyAtH; hint_free [discovery.Link.ns_ready_at]

theorem nsReady_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 w now :
    discovery.Link.ns_ready mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w now =
    nsReadyH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w now := by
  unfold nsReadyH; hint_free [discovery.Link.ns_ready]

theorem readyAt_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 i :
    Link.ready_at mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) i =
    readyAtH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) i := by
  unfold readyAtH; hint_free [Link.ready_at]

theorem queueUp_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 u cap :
    Link.queue_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) u cap =
    (queueUpH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) u cap >>= fun p => ok (hintSnd h p)) := by
  unfold queueUpH; hint_free [upCapacity_hint, Link.queue_up]

theorem oweUp_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 u :
    Link.owe_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) u =
    (oweUpH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) u >>= fun r => ok (hintSnd h r)) := by
  unfold oweUpH; hint_free [queueUp_hint, Link.owe_up]

theorem schedule_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 t :
    Link.schedule mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) t =
    (scheduleH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) t >>= fun r => ok (withHint h r)) := by
  unfold scheduleH; hint_free [Link.schedule]

theorem noteNsEvicted_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 w :
    discovery.Link.note_ns_evicted mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w =
    (noteNsEvictedH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) w >>= fun r => ok (withHint h r)) := by
  unfold noteNsEvictedH; hint_free [discovery.Link.note_ns_evicted]

theorem routersChanged_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) (count : U64) :
    discovery.Link.routers_changed mem (withHint h self) count =
    (discovery.Link.routers_changed mem (withHint EHint self) count >>= fun r => ok (withHint h r)) := by
  cases self
  hint_free [discovery.Link.routers_changed, discovery.Link.owe_parameters,
    discovery.Link.parameters, Link.owe_up, queueUp_hint]

theorem passRouter_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 router :
    discovery.Link.pass_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) router =
    (passRouterH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) router >>= fun r => ok (withHint h r)) := by
  unfold passRouterH
  hint_free [discovery.Link.pass_router, discovery.Link.router_place, discovery.Link.routers_changed,
    discovery.Link.owe_parameters, discovery.Link.parameters, Link.owe_up, queueUp_hint]

theorem removeRouter_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 router :
    discovery.Link.remove_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) router =
    (removeRouterH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) router >>= fun r => ok (withHint h r)) := by
  unfold removeRouterH
  hint_free [discovery.Link.remove_router, discovery.Link.routers_changed,
    discovery.Link.owe_parameters, discovery.Link.parameters, Link.owe_up, queueUp_hint]

theorem giveUpPlace_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 ev :
    discovery.Link.give_up_place mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) ev =
    (giveUpPlaceH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) ev >>= fun r => ok (hintSnd h r)) := by
  unfold giveUpPlaceH; hint_free [upCapacity_hint, queueUp_hint, discovery.Link.give_up_place]

theorem dropOwedNaToLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (dest : U128) (sz : Usize) :
    ∀ (n : Nat) (k : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      f18.val + (Usize.max - k.val) ≤ n →
      discovery.Link.drop_owed_na_to_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k =
      (dropOwedNaToLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k >>= fun r => ok (hintRow h r)) := by
  intro n; induction n with
  | zero =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.drop_owed_na_to_loop]
    conv_rhs => rw [dropOwedNaToLoopH, discovery.Link.drop_owed_na_to_loop]
    have hlt : ¬ (k < f18) := by scalar_tac
    hint_free [hlt]
  | succ n ih =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.drop_owed_na_to_loop]
    conv_rhs => rw [dropOwedNaToLoopH, discovery.Link.drop_owed_na_to_loop]
    by_cases hlt : k < f18
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f18) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.drop_owed_na_to_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k1 =
          (dropOwedNaToLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k1 >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      have ihp : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.drop_owed_na_to_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k =
          (dropOwedNaToLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free [Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · hint_free [hlt]

theorem dropOwedNaToLoop_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 dest sz k :
    discovery.Link.drop_owed_na_to_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k =
    (dropOwedNaToLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest sz k >>= fun r => ok (hintRow h r)) :=
  dropOwedNaToLoop_hint_meas mem dest sz _ k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)

theorem dropOwedNaTo_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 dest :
    discovery.Link.drop_owed_na_to mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest =
    (dropOwedNaToH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) dest >>= fun r => ok (withHint h r)) := by
  unfold dropOwedNaToH; hint_free [dropOwedNaToLoop_hint, discovery.Link.drop_owed_na_to]

theorem resolveOwedNaLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (now : U64) (dest : U128) (lk : Array U8 6#usize) (sz : Usize) :
    ∀ (n : Nat) (k : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      f18.val + (Usize.max - k.val) ≤ n →
      discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k =
      (resolveOwedNaLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k >>= fun r => ok (hintRow h r)) := by
  intro n; induction n with
  | zero =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.resolve_owed_na_loop]
    conv_rhs => rw [resolveOwedNaLoopH, discovery.Link.resolve_owed_na_loop]
    have hlt : ¬ (k < f18) := by scalar_tac
    hint_free [deferredBefore_hint, hlt]
  | succ n ih =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.resolve_owed_na_loop]
    conv_rhs => rw [resolveOwedNaLoopH, discovery.Link.resolve_owed_na_loop]
    by_cases hlt : k < f18
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f18) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k1 =
          (resolveOwedNaLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k1 >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      have ihp : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k =
          (resolveOwedNaLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free [deferredBefore_hint, Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · hint_free [deferredBefore_hint, hlt]

theorem resolveOwedNaLoop_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now dest lk sz k :
    discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k =
    (resolveOwedNaLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest lk sz k >>= fun r => ok (hintRow h r)) :=
  resolveOwedNaLoop_hint_meas mem now dest lk sz _ k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)

theorem resolveOwedNa_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now dest en :
    discovery.Link.resolve_owed_na mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest en =
    (resolveOwedNaH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now dest en >>= fun r => ok (withHint h r)) := by
  unfold resolveOwedNaH; hint_free [resolveOwedNaLoop_hint, discovery.Link.resolve_owed_na]

theorem failResolution6_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now addr :
    discovery.Link.fail_resolution6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now addr =
    (failResolution6H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now addr >>= fun r => ok (withHint h r)) := by
  unfold failResolution6H
  hint_free [upCapacity_hint, queueUp_hint, dropOwedNaTo_hint, schedule_hint, passRouter_hint,
    discovery.Link.fail_resolution6]

theorem finishApply6_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now a p :
    discovery.Link.finish_apply6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a p =
    (finishApply6H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a p >>= fun r => ok (withHint h r)) := by
  unfold finishApply6H
  hint_free [schedule_hint, nsReadyAt_hint, resolveOwedNa_hint, discovery.Link.finish_apply6]

theorem apply6_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now addr after1 actions confirmed :
    discovery.Link.apply6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now addr after1 actions confirmed =
    (apply6H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now addr after1 actions confirmed >>= fun r => ok (withHint h r)) := by
  unfold apply6H
  obtain ⟨routers, solicit, queued⟩ := actions
  cases after1 <;> cases routers <;>
    hint_free_lite [Bool.false_eq_true, claimOf_hint, failResolution6_hint, finishApply6_hint,
      giveUpPlace_hint, noteNsEvicted_hint, removeRouter_hint, LinkEffect.resolution_for_eq,
      discovery.Link.apply6]

theorem dadTimer_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now i :
    discovery.Link.dad_timer mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i =
    (dadTimerH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i >>= fun r => ok (withHint h r)) := by
  unfold dadTimerH; hint_free [oweUp_hint, discovery.Link.dad_timer]

theorem neighbourTimer_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now n :
    discovery.Link.neighbour_timer mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now n =
    (neighbourTimerH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now n >>= fun r => ok (withHint h r)) := by
  unfold neighbourTimerH; hint_free [apply6_hint, discovery.Link.neighbour_timer]

theorem expireAnycastOwedLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (sz : Usize) :
    ∀ (n : Nat) (k : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      f18.val + (Usize.max - k.val) ≤ n →
      discovery.Link.expire_anycast_owed_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k =
      (expireAnycastOwedLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k >>= fun r => ok (hintRow h r)) := by
  intro n; induction n with
  | zero =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.expire_anycast_owed_loop]
    conv_rhs => rw [expireAnycastOwedLoopH, discovery.Link.expire_anycast_owed_loop]
    have hlt : ¬ (k < f18) := by scalar_tac
    hint_free [deferredBefore_hint, hlt]
  | succ n ih =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.expire_anycast_owed_loop]
    conv_rhs => rw [expireAnycastOwedLoopH, discovery.Link.expire_anycast_owed_loop]
    by_cases hlt : k < f18
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f18) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.expire_anycast_owed_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k1 =
          (expireAnycastOwedLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k1 >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      have ihp : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.expire_anycast_owed_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k =
          (expireAnycastOwedLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 i1 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free [deferredBefore_hint, Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · hint_free [deferredBefore_hint, hlt]

theorem expireAnycastOwedLoop_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now sz k :
    discovery.Link.expire_anycast_owed_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k =
    (expireAnycastOwedLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now sz k >>= fun r => ok (hintRow h r)) :=
  expireAnycastOwedLoop_hint_meas mem now sz _ k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)

theorem expireAnycastOwed_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now :
    discovery.Link.expire_anycast_owed mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now =
    (expireAnycastOwedH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now >>= fun r => ok (withHint h r)) := by
  unfold expireAnycastOwedH; hint_free [expireAnycastOwedLoop_hint, discovery.Link.expire_anycast_owed]

theorem nextDueLoop1_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (cache : Slice nd.Neighbour6) :
    ∀ (n : Nat) (place : Usize) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due,
      Usize.max - place.val ≤ n →
      discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place =
      nextDueLoop1H mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place := by
  intro n; induction n with
  | zero =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1H, discovery.Link.next_due_loop1]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    hint_free [nsReadyAt_hint, hno]
  | succ n ih =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1H, discovery.Link.next_due_loop1]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due,
          discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache i1 =
          nextDueLoop1H mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache i1 :=
        fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due =>
          ih i1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due (by scalar_tac)
      hint_free [nsReadyAt_hint, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => hlt (by scalar_tac)
      hint_free [nsReadyAt_hint, hno]

theorem nextDueLoop1_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place :
    discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place =
    nextDueLoop1H mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due cache place :=
  nextDueLoop1_hint_meas mem cache _ place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 due (le_refl _)

theorem nextDue_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 :
    discovery.Link.next_due mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) =
    nextDueH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) := by
  unfold nextDueH; hint_free [nextDueLoop1_hint, discovery.Link.next_due]

end Base

end StackGlue.Poll.LinkHintFree

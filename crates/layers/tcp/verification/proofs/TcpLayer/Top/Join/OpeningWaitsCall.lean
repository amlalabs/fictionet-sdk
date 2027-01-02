import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.NoHangs.Fixed.Silent
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Top.Calls.HandshakesKnown
import TcpLayer.Top.Calls.OfferNumbers
import TcpLayer.Top.Join.OpeningWaits
import TcpLayer.Top.Join.ResolutionHost.CallRows

/-! # A call of the application keeps what waits at an opening, and what is known of the connections that are being opened -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerNoHangs TcpLayerTopJoin TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h : List LayerEv}

/-- The setting that offers ECN runs the clock and writes rows. -/
private theorem offer_of_call {now : U64} {q : HostQ} {x : HostA} (run : inPlaceCall mem s now q = ok (x, next))
    (offers : OffersEcn q.1) : ∃ slot answer, Tcp.host_call mem s now (.Set slot (.Ecn true)) = ok (answer, next) := by
  obtain ⟨_, data⟩ := q
  obtain ⟨slot, rfl⟩ := offers
  unfold inPlaceCall at run
  obtain ⟨⟨answer, _⟩, called, last⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj last
  exact ⟨slot, answer, called⟩

/-- A call takes no reply from the queue. -/
private theorem queue_of_call {now : U64} {q : HostQ} {x : HostA}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (run : inPlaceCall mem s now q = ok (x, next)) :
    TcpEffect.QueueStays mem s next := by
  by_cases ecn : OffersEcn q.1
  · obtain ⟨_, _, called⟩ := offer_of_call run ecn
    rw [TcpEffect.Tcp.host_call_eq] at called
    obtain ⟨⟨_, _⟩, clock, set⟩ := Library.bind_ok_inv called
    obtain ⟨_, rfl⟩ := TcpLayerGeneration.host_set_only set
    exact (step_clock_kept (scope := .silent) clock (.refl _)).queue.trans (.of_same rfl rfl rfl)
  · exact (call_kept (scope := .silent) before run ecn fun _ => trivial).queue

/-- **What is known of the connections that are being opened, after a call.** -/
theorem _root_.TcpTop.HandshakesKnown.of_call {now : U64} {q : HostQ} {x : HostA} (known : TcpTop.HandshakesKnown mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (run : inPlaceCall mem s now q = ok (x, next))
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.above (.call q), .up (.answer x)])) :
    TcpTop.HandshakesKnown mem next (log ++ es) := by
  refine known.kept before after (fun i row slot => ?_) (by simp)
  by_cases ecn : OffersEcn q.1
  · obtain ⟨_, _, called⟩ := offer_of_call run ecn
    exact ((TcpTop.offer_numbers laws called).back i row slot).imp fun _ => .imp_right fun number was =>
      (number.settled.resolve_left id was).1
  · exact (TcpTop.NumbersKept.of_kept (call_kept (scope := ⟨0, True, False, False⟩) before run ecn
      fun _ => trivial)).settled id slot

/-- While a connection's SYN is not acknowledged, it was there before the call and the events do not open it, or they open it. -/
theorem logged_of_call {q : HostQ} {x : HostA}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.above (.call q), .up (.answer x)]))
    (rows : CallRows mem s next q.1 x.1) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem next i row)
    (four : HasFourTuple row.state) : OpenedBy mem s next log es i row := by
  have stayed {old} (prior : SlotSome mem s i old) (same : Continues old row) : OpenedBy mem s next log es i row := by
    obtain ⟨_, _, inv, -⟩ := before.witness
    obtain ⟨_, active, -⟩ := active_of_open inv.1 prior fun closed => by have := same.was; rw [closed] at this; exact this
    have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same.named]
    exact .inl ⟨⟨old, prior, same⟩, unopened_of_untaken before after (by simp) (here ▸ active.in_names)⟩
  have others {at_ : Usize} (held : RowsKeptBut mem at_ s next) (here : ¬ i = at_) : OpenedBy mem s next log es i row :=
    have ⟨_, prior, same⟩ := held.back i row here slot
    stayed prior ((Continues.of_held same.toHeldAs same.pair four).resolve_right id)
  cases rows with
  | kept same =>
    obtain ⟨_, prior, kept⟩ := same.back i row slot
    exact stayed prior ((Continues.of_held kept.1.toHeldAs kept.1.pair four).resolve_right id)
  | @opened at_ _ _ _ _ held there _ _ _ _ _ marked =>
    by_cases here : i = at_
    · subst here
      cases SlotSome.unique slot there
      obtain ⟨_, last, ran, queue⟩ := marked four
      obtain ⟨owed, start, len⟩ := Prod.mk.inj queue |>.imp_right Prod.mk.inj
      have ring : OwedRing (owedLaw laws) last := by
        obtain ⟨inside, fits⟩ := after.clock_inv.owed_ring
        exact ⟨by rwa [← owed, ← start], by rwa [← owed, ← len]⟩
      exact .of_first before after slot four (len ▸ (GoFirst.of_opening laws ring ran).stays ring (.of_same owed start len) le_rfl)
    · exact others held here
  | @released who old _ _ _ held prior _ there holder =>
    by_cases here : i = who.row
    · subst here
      cases SlotSome.unique slot there
      have same : SameHolder old { row with orphaned := old.orphaned } := .of_waiter holder.2
      have ⟨was, named, ends, forward⟩ := (Continues.of_held same.toHeldAs same.pair four).resolve_right id
      exact stayed prior ⟨was, named, ends, forward⟩
    · exact others held here

/-- An active OPEN marks what is owed for its pair, and every other call opens no connection. -/
theorem OpeningWaits.of_call {now : U64} {q : HostQ} {x : HostA} (waits : OpeningWaits mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (run : inPlaceCall mem s now q = ok (x, next))
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [.above (.call q), .up (.answer x)]))
    (rows : CallRows mem s next q.1 x.1) : OpeningWaits mem next (log ++ es) :=
  waits.opened before (after.host_queue.owed_match.imp fun _ => And.left) (queue_of_call before run) fun slot four _ =>
    logged_of_call before after rows slot four

end TcpLayerTopInv

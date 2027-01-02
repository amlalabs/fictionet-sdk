import LayerTcpAcceptance.LessonKept
import LayerTcpAcceptance.NamedAnswers
import LayerTcpAcceptance.ReadsTags
import RfcFormTcpUniqPlaces
import TcpLayer.Lemmas.Handshake.Icmp.ReportLesson
import TcpLayer.Lemmas.Readings.InFlight
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RecordEveryReading

/-! # What an ICMP error teaches the host

After an ICMP error arrived, the host keeps the lesson of it if, in every reading of the log, the error quotes
a segment of an open connection that is sent and not acknowledged (`error_teaches`, `lesson_is_kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerTopHandshakeIcmpLesson
open fictionet_interface_datagrams (TooBig)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

section arrival

variable {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle} {cs : Nat → List (Inc Msg)} {now : U64} {proto : U8}
  {e : fictionet_interface_datagrams.Errored (Slice U8)} {a : fictionet_core.layer.Arrival Ab Rf} {t : TooBig}

/-- The arrival of an ICMP error reports it. -/
private theorem finds (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) : ReportFinds mem s s' e := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.toRel.witness
  exact arrive_finds laws (rows.count_ok.imp fun _ is => is.1) run

/-- The lesson the host keeps after an ICMP error is the lesson of that error, in every reading. -/
theorem error_teaches (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) (reads : Reads mem c l cs)
    (is : s'.too_big = some t) : Lesson cs l (.Upward (.Error proto e)) t := by
  cases finds rel run with
  | nothing kept => rw [kept] at is; cases is
  | row i row number pos slot four quotes lift kept _ =>
    obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨own, ownReads, rows, -, -⟩ := base.toRel.witness
    obtain ⟨inc, lastInc, matched, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
    have active : ActiveRowInc c.deviceMtu.val mem laws s own (project l) i row inc :=
      ⟨slot, fun closed => by rw [closed] at four; exact four, lastInc, matched⟩
    have record := (recordAt_same_reading base.toRel ownReads rows reads.tags matched.in_names).trans
      (TcpLayerTopHandshakeArriveDispatch.recordAt_tcb ownReads rows slot four)
    obtain ⟨d, lastD, isD, live⟩ := reads.open_last matched.in_names (by rw [record]; exact List.cons_ne_nil _ _)
    split at kept
    next inside =>
      refine ⟨proto, e, _, _, d, rfl, quotes.tcp, ?_, quotes.pair, matched.in_names,
        by rw [record]; exact List.mem_singleton_self _, isD, ?_⟩
      · rw [DatagramsEffect.errored_too_big_eq, ← kept, is]
      · exact (seqInFlight_same ownReads rows reads.tags active lastD live _).trans
          ((seqInFlight_iff rows active four quotes.sequence lift).mpr inside)
    next => rw [kept] at is; cases is

/-- The lesson of an ICMP error for a connection of the log is kept. -/
theorem lesson_is_kept (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) (reads : Reads mem c l cs)
    {p : Lookup.Pair AddressesRoutes.Address} {nm : Nat} {last : Inc Msg} (tcp : e.protocol.val = 6)
    (big : fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e = ok (some t))
    (pair : icmpQuotedPair (tcpErroredOf e) = some p) (named : nm ∈ HostForm.names (toHostLog (project l)))
    (open_ : p ∈ (recordAt cs (toHostLog (project l)) nm).tcbs) (isLast : lastLog (cs nm) = some last)
    (flight : (tcpErroredOf e).seqInFlight last.agreed (proj (entries last.log)) = true) :
    s'.too_big = some t := by
  have found := finds rel run
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨own, ownReads, rows, -, -⟩ := base.toRel.witness
  have record := recordAt_same_reading base.toRel ownReads rows reads.tags named
  obtain ⟨j, held, slotHeld, rfl, fourHeld, ownRecord⟩ :
      ∃ j held, SlotSome mem s j held ∧ slotRecordId j held = nm ∧ HasFourTuple held.state ∧
        recordAt own (toHostLog (project l)) nm = ⟨[endsToPair held.ends], []⟩ := by
    rcases TcpLayerTopHandshakeArriveDispatch.recordAt_of_mem_names ownReads rows named with
      none_ | ⟨_, _, _, _, _, none_⟩ | row
    · rw [record, none_] at open_; cases open_
    · rw [record, none_] at open_; cases open_
    · exact row
  obtain ⟨d, lastD, isD, live⟩ := reads.open_last named (List.ne_nil_of_mem open_)
  obtain rfl := Option.some.inj (isD.symm.trans isLast)
  rw [record, ownRecord] at open_
  obtain rfl := List.mem_singleton.mp open_
  cases found with
  | nothing _ unmatched => exact (unmatched tcp j held slotHeld fourHeld pair).elim
  | row i row number pos slot four quotes lift kept _ =>
    have ends : row.ends = held.ends := TcpLayerTopHandshakeOpen.endsToPair_inj
      (Option.some.inj (quotes.pair.symm.trans pair))
    obtain rfl : i = j := by_contra fun other => rows.unique_tcb i j row held other slot slotHeld four fourHeld ends
    obtain ⟨_, _, _, read⟩ := slot
    obtain ⟨_, _, _, readHeld⟩ := id slotHeld
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans readHeld))
    obtain ⟨inc, lastInc, matched, -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slotHeld fourHeld
    have active : ActiveRowInc c.deviceMtu.val mem laws s own (project l) i row inc :=
      ⟨slotHeld, fun closed => by rw [closed] at fourHeld; exact fourHeld, lastInc, matched⟩
    have inside := (seqInFlight_iff rows active fourHeld quotes.sequence lift).mp
      ((seqInFlight_same ownReads rows reads.tags active lastD live _).symm.trans flight)
    rw [kept, ite_eq_left inside]
    exact Library.ok_inj ((DatagramsEffect.errored_too_big_eq e).symm.trans big)

/-- The lesson kept after an ICMP error was taught by it. -/
theorem error_keeps_lesson (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) :
    LessonKept mem c s' l (h ++ [.below (.Upward (.Error proto e))]) := by
  intro t is
  refine ⟨l, [], h, [], _, (List.append_nil l).symm, rfl, ?_, fun cs reads => error_teaches rel run reads is⟩
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨own, ownReads, -⟩ := base.toRel.witness
  rw [tcpCookieTags_eq_map] at ownReads
  exact ⟨own, ownReads⟩

end arrival

end TcpLayerAcceptance

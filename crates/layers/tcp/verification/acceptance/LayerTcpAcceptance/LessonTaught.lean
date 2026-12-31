import LayerTcpAcceptance.LessonKept
import LayerTcpAcceptance.NamedAnswers
import LayerTcpAcceptance.ReadsTags
import RfcFormTcpUniqPlaces
import TcpLayer.Lemmas.Handshake.Icmp.ReportLesson
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.ReadingPathLimit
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

section readings

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs ds : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc d : Inc Msg}

theorem seqInFlight_protoRel {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (rel : Uniq.ProtoRel p₁ p₂)
    (e : IcmpError Msg) : e.seqInFlight a₁ p₁ = e.seqInFlight a₂ p₂ := by
  obtain ⟨iss, una, nxt, -⟩ := Uniq.sndState_core_eq a₁ a₂ rel
  unfold IcmpError.seqInFlight
  dsimp only
  rw [iss, una, nxt]

private theorem not_in_flight {a : Agreed} {p : List Event} (none_ : ourSyns p = []) (e : IcmpError Msg) :
    e.seqInFlight a p = false := by
  unfold IcmpError.seqInFlight
  simp [SendStream.iss_none_of_ourSyns_nil p none_]

/-- A quoted sequence number of an open connection is in flight in every reading or in none. -/
theorem seqInFlight_same
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (last : (ds (slotRecordId i row)).getLast? = some d) (live : ended d.proto = false) (e : IcmpError Msg) :
    e.seqInFlight d.agreed d.proto = e.seqInFlight inc.agreed inc.proto := by
  obtain ⟨_, _, lastInc, matched⟩ := active
  have named := matched.in_names
  have first := own.1 _ named
  have second := reads.1 _ named
  by_cases busy : inc.proto = []
  · rw [busy, not_in_flight (a := inc.agreed) (p := []) rfl]
    refine not_in_flight (by_contra fun some_ => ?_) e
    have fresh : Uniq.pevs d ≠ [] := by
      intro none_
      rw [Uniq.proto_eq_carried_append_pevs, none_, List.append_nil] at some_
      exact some_ (Uniq.no_own_syn_carried second (List.mem_of_getLast? last))
    obtain ⟨c, member, rel⟩ := Uniq.recReads_proto_back first second (rows.reopen_no_syn_data _ named)
      (rows.listen_start_clean _ named) (List.mem_of_getLast? last) fresh
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    have same := Uniq.getLast_of_live first.2.1 at_ ((Uniq.ended_protoRel rel).trans live)
    obtain rfl := Option.some.inj (same.symm.trans lastInc)
    refine some_ ?_
    rw [show d.proto = [] from List.eq_nil_of_length_eq_zero (by rw [← rel.length, busy]; rfl)]
    rfl
  · obtain ⟨d', last', rel⟩ := TcpLayerSizeRefusal.last_protoRel first second
      (rows.reopen_no_syn_data _ named) (rows.listen_start_clean _ named) lastInc matched.not_ended busy
    obtain rfl := Option.some.inj (last'.symm.trans last)
    exact (seqInFlight_protoRel rel e).symm

/-- The host's check of the quoted sequence number is RFC 5927's (4.1). -/
theorem seqInFlight_iff (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state)
    {e : IcmpError Msg} {number : U32} {pos : U64} (sequence : e.quotedSeq = some (UInt32.ofNat number.val))
    (lift : seq.lift_seq row.send.una number = ok pos) :
    e.seqInFlight inc.agreed inc.proto = true ↔ row.send.una ≤ pos ∧ pos < row.send.max := by
  obtain ⟨slot, _, _, matched⟩ := active
  have sound := (rows.slot_wf i row slot).connected four
  have low := sound.iss_le_una
  have next := sound.una_le_next
  have high := sound.next_le_max
  have limit := sound.max_lt_limit
  have span := span_of_room sound.send_room
  have cap : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have small : row.send.una.val < 2 ^ 62 := by omega
  by_cases sent : row.send.iss.val < row.send.max.val
  · obtain ⟨iss, una, nxt, -⟩ := matched.snd_sync four sent
    constructor
    · intro flight
      by_contra outside
      rw [TcpLayerTopHandshakeIcmpSpecs.seqInFlight_eq_false_of_outside_lift una nxt sequence small
        (by omega) span lift (by
          rcases Nat.lt_or_ge pos.val row.send.una.val with below | above
          · exact .inl below
          · exact .inr (Nat.le_of_not_lt fun under => outside ⟨above, under⟩))] at flight
      cases flight
    · rintro ⟨above, under⟩
      exact TcpLayerTopHandshakeIcmpSpecs.seqInFlight_of_lift_seq (by rw [iss]; rfl) una nxt sequence
        (by have := sound.iss_min; have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val; omega)
        small span lift above under
  · rw [not_in_flight (matched.unsent_syn_no_syns four (by omega)).1]
    refine ⟨nofun, fun ⟨above, under⟩ => ?_⟩
    have above' : row.send.una.val ≤ pos.val := above
    have under' : pos.val < row.send.max.val := under
    omega

end readings

section arrival

variable {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle} {cs : Nat → List (Inc Msg)} {now : U64} {proto : U8}
  {e : fictionet_interface_datagrams.Errored (Slice U8)} {a : fictionet_core.layer.Arrival Ab Rf} {t : TooBig}

/-- The arrival of an ICMP error steps the clock and reports the error. -/
private theorem finds (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) : ReportFinds mem s s' e := by
  replace run := (TcpEffect.Tcp.arrive_ready_mtu_eq mem s now (.Upward (.Error proto e))).symm.trans run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨reported, report, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem clock
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.toRel.witness
  have found := report_finds laws (rows.count_ok.imp fun _ is => is.1) report
  cases found with
  | nothing kept unmatched => exact .nothing kept unmatched
  | row i row number pos slot four quotes lift kept => exact .row i row number pos slot four quotes lift kept

/-- The lesson the host keeps after an ICMP error is the lesson of that error, in every reading. -/
theorem error_teaches (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s')) (reads : Reads mem c l cs)
    (is : s'.too_big = some t) : Lesson cs l (.Upward (.Error proto e)) t := by
  cases finds rel run with
  | nothing kept => rw [kept] at is; cases is
  | row i row number pos slot four quotes lift kept =>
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
  | row i row number pos slot four quotes lift kept =>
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

import DatagramsInterface.Effect.TooBig
import Library
import TcpLayer.Effect.Icmp.SentUnacknowledged
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Late.ClosedRow

/-! # What `Tcp::report` keeps for the layer below

`Tcp::report` keeps the lesson of an ICMP error when the error quotes a segment of an open connection that
is sent and not acknowledged (`report_finds`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeIcmpSpecs TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopHandshakeArriveDispatch
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerTopHandshakeIcmpLesson

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The error `e` quotes the segment `number` of the connection of `row`. -/
structure Quotes (e : fictionet_interface_datagrams.Errored (Slice U8)) (row : conn.Conn Bf Rn)
    (number : U32) : Prop where
  tcp : e.protocol.val = 6
  pair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends)
  sequence : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat number.val)

/-- What `Tcp::report` finds: no open connection sent the segment that the error quotes, and it keeps no
lesson; or the row of the connection that sent it, and it keeps the lesson if the segment is not
acknowledged yet. A hard error for such a segment ends a connection
that is being opened, and one for another segment changes nothing. -/
inductive ReportFinds (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) : Prop
  | nothing (kept : s'.too_big = none)
      (unmatched : e.protocol.val = 6 → ∀ i row, SlotSome mem s i row → HasFourTuple row.state →
        icmpQuotedPair (tcpErroredOf e) ≠ some (endsToPair row.ends))
  | row (i : Usize) (row : conn.Conn Bf Rn) (number : U32) (pos : U64) (slot : SlotSome mem s i row)
      (four : HasFourTuple row.state) (quotes : Quotes e row number)
      (lift : seq.lift_seq row.send.una number = ok pos)
      (kept : s'.too_big = if row.send.una ≤ pos ∧ pos < row.send.max then
        DatagramsEffect.erroredTooBigOf e else none)
      (ended : icmp.reading (DatagramsEffect.erroredMessageOf e) (tcpErroredOf e).ipv6 = ok .Hard →
        row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
        ∀ next, SlotSome mem s' i next → next.incarnation.state = .Closed ∨ next.incarnation.state = .Listen ∨
          next = row ∧ ¬ (row.send.una ≤ pos ∧ pos < row.send.max))

theorem report_finds (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (run : Tcp.report mem s e = ok s') : ReportFinds mem s s' e := by
  have silent (same : ok { s with too_big := none } = ok s')
      (none_ : e.protocol.val = 6 → icmpQuotedPair (tcpErroredOf e) = none) : ReportFinds mem s s' e := by
    obtain rfl := ok_inj same
    exact .nothing rfl fun six i row _ _ is => nomatch (none_ six).symm.trans is
  rw [TcpEffect.Tcp.report_eq] at run
  split at run
  next other =>
    exact silent run fun six => by
      rw [show e.protocol = 6#u8 from UScalar.eq_of_val_eq six] at other
      cases other
  rename_i six
  replace six : e.protocol.val = 6 := by simpa using six
  obtain ⟨bytes, readBytes, -, bytesLength, -⟩ := errored_bytes_spec e
  rw [readBytes, bind_ok] at run
  dsimp only at run
  split at run
  next short =>
    exact silent run fun _ => by
      have : (Slice.len bytes).val < 2 := short
      refine ite_eq_right fun ⟨control, _⟩ => ?_
      rw [← bytesLength] at control
      rw [Slice.len_val, Slice.length] at this
      omega
  rename_i long
  have control : 2 ≤ (tcpErroredOf e).messageLength := by
    have : ¬ (Slice.len bytes).val < 2 := long
    rw [Slice.len_val, Slice.length] at this
    omega
  obtain ⟨quoted, readQuoted, quotedVal⟩ := errored_quoted_spec e
  rw [readQuoted, bind_ok] at run
  split at run
  next short =>
    exact silent run fun _ => by
      refine (report_discards_incomplete_tcp_quote mem s e ?_).2
      obtain ⟨again, readAgain, octets⟩ := errored_quoted_readback e
      obtain rfl := ok_inj (readQuoted.symm.trans readAgain)
      have : (Slice.len quoted).val < 8 := short
      rw [← octets]
      simpa [Slice.len_val, Slice.length, tcpOcts] using this
  rename_i enough
  have eight : 8 ≤ quoted.val.length := by
    have : ¬ (Slice.len quoted).val < 8 := enough
    rw [Slice.len_val, Slice.length] at this
    omega
  rw [TcpEffect.transport_network_eq, bind_ok, errored_ipv6_spec, bind_ok] at run
  obtain ⟨sixth, family, run⟩ := bind_ok_inv run
  replace family : sixth = quotedNetworkIpv6 (TcpEffect.endpointsNetwork e.quoted_endpoints) := by
    revert family
    cases TcpEffect.endpointsNetwork e.quoted_endpoints <;> exact fun is => (ok_inj is).symm
  subst family
  split at run
  next differs =>
    exact silent run fun _ =>
      icmp_quoted_pair_none e _ rfl (.inl (by simpa using differs))
  rename_i agrees
  replace agrees : (tcpErroredOf e).ipv6 = quotedNetworkIpv6 (TcpEffect.endpointsNetwork e.quoted_endpoints) :=
    by simpa using agrees
  rw [lift, bind_ok] at run
  split at run
  next malformed =>
    exact silent run fun _ =>
      icmp_quoted_pair_none e _ rfl (.inr ((malformed_header_iff _ _).mp malformed))
  rename_i well
  replace well : (tcpErroredOf e).ipv6 = false → ipv4HeaderLengthOk e.quoted_header_len.val = true :=
    fun v4 => Bool.eq_true_of_ne_false fun bad => well ((malformed_header_iff _ _).mpr ⟨v4, bad⟩)
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair, lift, bind_ok] at run
  obtain ⟨b0, at0, run⟩ := bind_ok_inv run
  obtain ⟨w0, sh0, run⟩ := bind_ok_inv run
  obtain ⟨b1, at1, run⟩ := bind_ok_inv run
  obtain ⟨b2, at2, run⟩ := bind_ok_inv run
  obtain ⟨w2, sh2, run⟩ := bind_ok_inv run
  obtain ⟨b3, at3, run⟩ := bind_ok_inv run
  obtain ⟨b4, at4, run⟩ := bind_ok_inv run
  obtain ⟨w4, sh4, run⟩ := bind_ok_inv run
  obtain ⟨b5, at5, run⟩ := bind_ok_inv run
  obtain ⟨w5, sh5, run⟩ := bind_ok_inv run
  obtain ⟨b6, at6, run⟩ := bind_ok_inv run
  obtain ⟨w6, sh6, run⟩ := bind_ok_inv run
  obtain ⟨b7, at7, run⟩ := bind_ok_inv run
  obtain ⟨from_, readFrom, fromVal⟩ := quoted_be16_val b0 b1
  obtain ⟨to_, readTo, toVal⟩ := quoted_be16_val b2 b3
  obtain ⟨number, readSeq, seqVal⟩ := quoted_be32_val b4 b5 b6 b7
  simp only [lift, bind_ok, sh0] at readFrom
  simp only [lift, bind_ok, sh2] at readTo
  simp only [lift, bind_ok, sh4, sh5, sh6] at readSeq
  rw [ok_inj readFrom, ok_inj readTo, ok_inj readSeq] at run
  have octet (k : Nat) {i : Usize} {b : U8} (is : i.val = k) (inside : k < quoted.val.length)
      (read : Slice.index_usize quoted i = ok b) : b = quoted.val[k] := by
    subst is
    obtain ⟨b', read', val⟩ := Library.ok_of_spec (Slice.index_usize_spec quoted i inside)
    obtain rfl := ok_inj (read.symm.trans read')
    exact val
  obtain ⟨pair, sequence⟩ := icmp_quoted_pair_and_seq e quoted _ _ from_ to_ number control eight quotedVal
    rfl rfl agrees well
    (by rw [fromVal, octet 0 rfl (by omega) at0, octet 1 rfl (by omega) at1])
    (by rw [toVal, octet 2 rfl (by omega) at2, octet 3 rfl (by omega) at3])
    (by rw [seqVal, octet 4 rfl (by omega) at4, octet 5 rfl (by omega) at5, octet 6 rfl (by omega) at6,
      octet 7 rfl (by omega) at7])
  obtain ⟨count, counted⟩ := counted
  obtain ⟨found, connection, some_, none_⟩ := connection_spec laws.rows { s with too_big := none } count counted
    { network := TcpEffect.endpointsNetwork e.quoted_endpoints, local_port := from_, remote_port := to_ }
  rw [connection, bind_ok] at run
  cases found with
  | none =>
    obtain rfl := ok_inj run
    exact .nothing rfl fun _ i row slot four is =>
      none_ rfl i row slot ⟨four, TcpLayerTopHandshakeOpen.endsToPair_inj
        (Option.some.inj (is.symm.trans pair))⟩
  | some i =>
    obtain ⟨row, slot, four, ends⟩ := some_ i rfl
    replace slot : SlotSome mem s i row := slot
    obtain ⟨_, _, _, read⟩ := id slot
    obtain ⟨entry, back, readEntry, taken⟩ := laws.rows.1 s.rows i
    obtain rfl := ok_inj (readEntry.symm.trans read)
    obtain ⟨message, isMessage, run⟩ := bind_ok_inv run
    rw [taken, bind_ok] at run
    simp only [uncurry_apply_pair] at run
    rw [DatagramsEffect.errored_message_eq] at isMessage
    obtain rfl := ok_inj isMessage
    rw [DatagramsEffect.icmp_message_too_big_eq, bind_ok, TcpEffect.sent_unacknowledged_eq] at run
    obtain ⟨unacknowledged, sent, run⟩ := bind_ok_inv run
    obtain ⟨pos, lift, sent⟩ := bind_ok_inv sent
    obtain rfl := ok_inj sent
    obtain ⟨lesson, learned, run⟩ := bind_ok_inv run
    obtain ⟨⟨effect, row1⟩, told, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, aborts, run⟩ := bind_ok_inv run
    obtain ⟨row2, closes, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    have written {next} (there : SlotSome mem s' i next) : next = row2 := by
      obtain ⟨_, -, -, there⟩ := there
      have back := ((laws.rows.2.1 _ _ _ _ taken row2).2 i).trans (ite_eq_left rfl)
      split at run <;> obtain rfl := ok_inj run <;> exact Option.some.inj (ok_inj (there.symm.trans back))
    have kept : s'.too_big = lesson := by
      split at run <;> obtain rfl := ok_inj run <;> rfl
    refine .row i row number pos slot four ⟨six, by rw [ends]; exact pair, sequence⟩ lift (kept.trans ?_)
      fun hard opening next there => ?ended
    case ended =>
      obtain rfl := written there
      generalize answer : (effect, row1) = out at told
      cases (TcpEffect.icmp_error_with_quote_effect ..).mp told with
      | ordinary said =>
        obtain rfl := ok_inj (said.symm.trans hard)
        obtain ⟨rfl, -⟩ := Prod.mk.inj answer
        rcases opening with is | is <;> simp only [is, ite_true] at aborts <;> obtain rfl := ok_inj aborts <;>
          exact (TcpLayerLate.hard_closed closes).imp_right .inl
      | outside _ _ position out =>
        obtain rfl := ok_inj (position.symm.trans lift)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj answer
        obtain rfl := ok_inj aborts
        exact .inr (.inr ⟨(ok_inj closes).symm, fun inside => out.elim (not_lt_of_ge inside.1) (not_le_of_gt inside.2)⟩)
      | quench said | tooBig said | tooBigRetry said => cases ok_inj (said.symm.trans hard)
    rw [DatagramsEffect.errored_too_big_eq] at learned
    have v6 : (tcpErroredOf e).ipv6 = DatagramsEffect.erroredIsIpv6 e := by
      have := (errored_ipv6_spec e).symm.trans (DatagramsEffect.errored_ipv6_eq e)
      exact ok_inj this
    rw [v6] at learned
    split at learned
    next both =>
      obtain rfl := ok_inj learned
      simp only [Bool.and_eq_true, decide_eq_true_eq] at both
      exact (ite_eq_left ⟨both.2.1, both.2.2⟩).symm
    next neither =>
      obtain rfl := ok_inj learned
      split
      next inside =>
        have quiet : DatagramsEffect.isTooBigMessage (DatagramsEffect.erroredMessageOf e)
            (DatagramsEffect.erroredIsIpv6 e) = false := by
          by_contra big
          refine neither ?_
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by simpa using big, inside.1, inside.2⟩
        unfold DatagramsEffect.erroredTooBigOf
        exact (ite_eq_right (by
          rw [show e.icmp = DatagramsEffect.erroredMessageOf e from rfl, quiet]
          exact Bool.false_ne_true)).symm
      next => rfl

/-- The arrival of an ICMP error steps the clock and reports the error. -/
theorem arrive_finds (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {proto : U8}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} {answer}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (answer, s')) : ReportFinds mem s s' e := by
  replace run := (TcpEffect.Tcp.arrive_ready_mtu_eq mem s now (.Upward (.Error proto e))).symm.trans run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := bind_ok_inv run
  obtain ⟨reported, report, run⟩ := bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨-, is⟩ := TcpLayerStepClock.step_clock_ok mem clock
  have rows : stepped.rows = s.rows := by rw [is]
  have found := report_finds laws (rows ▸ counted) report
  rw [is] at found
  cases found with
  | nothing kept unmatched => exact .nothing kept unmatched
  | row i row number pos slot four quotes lift kept ended => exact .row i row number pos slot four quotes lift kept ended

end TcpLayerTopHandshakeIcmpLesson

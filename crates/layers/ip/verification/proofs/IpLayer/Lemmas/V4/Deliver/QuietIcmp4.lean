import IpLayer.Effect.V4.DeliverIcmp
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers

/-! # An ICMPv4 message that asks for nothing

`deliver_quiet4`: `v4.deliver` of a message that is neither a Redirect nor an Echo Request to the host. It is dropped,
or it is an error and goes up to the transport it quotes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}

/-- The ICMP message that native code reads in the datagram `p`. -/
theorem icmp_datagram (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) :
    ∃ message sum, IpEffect.IcmpDatagram h p message sum ∧ wire message.val = payload4 (wire p.val) ∧
      (sum = 0#u16 ↔ ChecksumVerifies (payload4 (wire p.val))) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, -⟩ := info
  have head := info.header_len_eq
  have total := info.total_len_eq
  have ends : h.header_len.val ≤ h.total_len.val := by
    rw [head, total]; exact info.well_formed.fields.header_le_total
  have fits : h.total_len.val ≤ p.length := by
    rw [total]; exact info.well_formed.fields.total_le_len.trans (wire_length _).le
  obtain ⟨message, sliced, value⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl => sl.val = p.val.slice h.header_len.val h.total_len.val ⦄ by
    step
    assumption)
  obtain ⟨sum, checksum, good⟩ := ok_of_spec (IpCodecWire.checksum_verifies message)
  have means : wire message.val = payload4 (wire p.val) := by
    rw [value, head, total]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
  change sum.val = 0 ↔ ChecksumVerifies (wire message.val) at good
  rw [means] at good
  exact ⟨message, sum, ⟨taken, icmp, sliced, checksum⟩, means,
    ⟨fun zero => good.mp (by rw [zero]; rfl), fun ok_ => UScalar.eq_of_val_eq (good.mpr ok_)⟩⟩

/-- The type of an ICMP message, as native code reads it. -/
theorem message_type {message : Slice U8} (long : 8 ≤ (wire message.val).length) :
    ∃ kind, Slice.index_usize message 0#usize = ok kind ∧ byteAt (wire message.val) 0 = kind.val := by
  rw [wire_length] at long
  obtain ⟨kind, read, is⟩ := slice_idx_ok message 0#usize 0 rfl (show 0 < message.val.length by omega)
  refine ⟨kind, read, ?_⟩
  rw [is]
  simp [byteAt, wire, List.getElem?_eq_getElem (show 0 < message.val.length by omega)]

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {g4 : List U32} {g6 : List U128} {link : fictionet_interface_packets.LinkCast} {cast : v4.Cast4}

/-- **`v4.deliver` of an ICMPv4 message that asks for nothing.** Only the clock of the host moves, to `host1`. -/
theorem deliver_quiet4 (q : Whole.State) (t : Nat) (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (whole : Whole4 (wire p.val)) (named : cast ≠ .Not) (known : cast ≠ .Acquiring)
    (valid : ∃ mtu, ConfigOk { c with mtu } e4 e6 g4 g6)
    (table : cast ≠ .Ours → ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host1.v4 = ok s4 ∧
      host1.v4_len.val ≤ s4.length ∧ s4.val.take host1.v4_len.val = e4)
    (addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (ours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (broadcast : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
      IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (multicast : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h)
    (ticks : IpEffect.ticked4 mem host now = ok host1)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧ ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ cast = .Ours)) :
    ∃ a out act, v4.deliver mem host now h { cast, link } p = ok (a, host1) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.icmp4 t (wire p.val) (castOf link) out act []) q ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧ ∃ pr err, u = .Upward (.Error pr err)) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, allowed⟩ := info
  have protocol : v4Protocol (wire p.val) = 1 := by rw [← info.protocol_eq, icmp]; rfl
  have accepted : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) :=
    ⟨info.well_formed, whole, addressed, info.clean⟩
  have receives {out : Host.Upward} {act : Icmp4Action}
      (recv : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) out)
      (answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths q.pmtu4 (emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 - 20) (wire p.val) (castOf link) act [] q.paths) :
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.icmp4 t (wire p.val) (castOf link) out act []) q :=
    StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
      icmp_protocol := protocol, accepted := ⟨accepted, allowed⟩, recv_icmp := recv
      answer := answer, rerouted := rerouted_refl _ _ _
      state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
  obtain ⟨message, sum, is, means, good⟩ := icmp_datagram taken icmp
  have length : (payload4 (wire p.val)).length = message.length := by rw [← means, wire_length]
  have run := IpEffect.deliver_icmp_eq mem host now { cast, link } is
  rw [ticks] at run
  by_cases bad : ((Slice.len message < 8#usize) || (sum != 0#u16)) = true
  · rw [ite_eq_left bad, bind_ok] at run
    have no : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
      intro yes
      obtain ⟨checks, long, -⟩ := yes.2.2 none
      unfold control4 at checks long
      rw [length] at long
      have notShort : ¬ (Slice.len message < 8#usize) := by change ¬ message.length < 8; omega
      simp [notShort, good.mpr checks] at bad
    exact ⟨.Done, .none, .discard, run, receives (fun yes => no yes.left) ⟨(absurd · no), fun _ => ⟨rfl, rfl, rfl⟩⟩,
      .inl ⟨rfl, rfl⟩⟩
  rw [ite_eq_right bad] at run
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have long : 8 ≤ (payload4 (wire p.val)).length := by
    have : ¬ message.length < 8 := bad.1
    omega
  have checks := good.mp bad.2
  obtain ⟨notRedirect, notAsked⟩ := quiet checks long
  obtain ⟨kind, read, type⟩ := message_type (message := message) (by rw [means]; exact long)
  rw [means] at type
  rw [read, bind_ok] at run
  have typed (k : U8) : kind = k ↔ byteAt (payload4 (wire p.val)) 0 = k.val := by rw [type, UScalar.eq_equiv]
  obtain ⟨d, meaning, payload⟩ := info.meaning
  obtain ⟨spec, isSpec, own, there⟩ := specDest_choice c e4 e6 g4 g6 (wire p.val) info.well_formed.1 (castOf link)
    addressed d meaning
  -- A message that is no error has nothing for a transport.
  have unquoted (error : ¬ (byteAt (payload4 (wire p.val)) 0 = 3 ∨ byteAt (payload4 (wire p.val)) 0 = 11 ∨
      byteAt (payload4 (wire p.val)) 0 = 12)) : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
    simp only [not_or] at error
    refine RecvIcmp4QuotedFields.none_of fun quoted => ?_
    have quote := quoted.error_quote
    rw [errorQuote4_icmp4Message_ne _ error.1 error.2.1 error.2.2] at quote
    cases quote
  by_cases echo : kind = 8#u8
  · have type8 := (typed _).mp echo
    have other : cast ≠ .Ours := fun ours => notAsked ⟨type8, ours⟩
    refine ⟨.Done, .none, .discard, run.trans ?_, receives (unquoted (by rw [type8]; decide))
      (answer4_echo_discard c e4 e6 g4 g6 q t link p h cast info.destination_eq named known broadcast multicast long d
        meaning payload spec isSpec own there type8 other), .inl ⟨rfl, rfl⟩⟩
    rw [ite_eq_left echo]
    cases cast <;> first | contradiction | simp [IpEffect.castOurs]
  have redirect : kind ≠ 5#u8 := fun five => notRedirect ((typed _).mp five)
  rw [ite_eq_right echo, ite_eq_right redirect, bind_ok] at run
  by_cases error : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
  · have type3 : byteAt (payload4 (wire p.val)) 0 = 3 ∨ byteAt (payload4 (wire p.val)) 0 = 11 ∨
        byteAt (payload4 (wire p.val)) 0 = 12 := error.imp (typed _).mp (.imp (typed _).mp (typed _).mp)
    have quote : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
      unfold icmp4Message errorQuote4; rcases type3 with is | is | is <;> simp [is]
    obtain ⟨act, answer⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link) d meaning payload
      spec isSpec own there long type3
    obtain ⟨mtu, valid⟩ := valid
    obtain ⟨up, quotes, told⟩ := ok_of_spec (quoted_spec mem { c with mtu } e4 e6 g4 g6 valid host1 h { cast, link } p table
      _ rfl info.well_formed info.header_len_eq info.total_len_eq info.ttl_eq info.source_eq info.destination_eq long
      named addressed ours broadcast)
    rw [ite_eq_right (by rcases error with rfl | rfl | rfl <;> decide), quotes, bind_ok] at run
    cases up with
    | none =>
      refine ⟨.Done, .none, act, run, receives (RecvIcmp4QuotedFields.none_of fun quoted => ?_) answer,
        .inl ⟨rfl, rfl⟩⟩
      have same := quoted.error_quote
      have upper := quoted.upper
      rw [quote, Option.some.injEq] at same
      have one := told quoted.protocol (by rw [same]; exact quoted.quoted_protocol)
      simp [hostOf, RfcFormIpReading.ipHostOf, one] at upper
    | some u =>
      obtain ⟨pr, dest, te, told⟩ := told
      obtain ⟨pr8, -, is⟩ := told.up_eq
      refine ⟨.Up u, _, act, run, receives (RecvIcmp4ErrorFields.spec {
          accepted := ⟨accepted, protocol, fun _ => ⟨checks, long, .inl ⟨?_, ?_⟩⟩⟩
          upper := by simp [hostOf, RfcFormIpReading.ipHostOf, told.not_icmp]
          quote := _, error_quote := quote, quoted_protocol := told.delivered
          dest_spec := dest, spec_dest := told.spec_dest, error_eq := rfl }) answer,
        .inr ⟨u, rfl, told.read, pr8, te, is⟩⟩
      · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
        rcases type3 with is | is | is <;> simp [icmpError4, is]
      · change byteAt (payload4 (wire p.val)) 0 ≠ 4
        omega
  · have no3 : ¬ (byteAt (payload4 (wire p.val)) 0 = 3 ∨ byteAt (payload4 (wire p.val)) 0 = 11 ∨
        byteAt (payload4 (wire p.val)) 0 = 12) :=
      fun is => error (is.imp (typed _).mpr (.imp (typed _).mpr (typed _).mpr))
    obtain ⟨act, answer⟩ := answer4_of_other_kind c e4 e6 g4 g6 q t link p long d meaning payload spec isSpec own there
      (no3 <| .inl ·) notRedirect (echo <| (typed _).mpr ·) (no3 <| .inr <| .inl ·) (no3 <| .inr <| .inr ·)
    refine ⟨.Done, .none, act, run.trans (ite_eq_left ?_), receives (unquoted no3) answer, .inl ⟨rfl, rfl⟩⟩
    simp only [not_or] at error
    simp [error]

end IpLayerV4

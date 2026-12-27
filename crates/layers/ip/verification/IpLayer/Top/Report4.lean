import IpLayer.Top.ErrorRate
import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Top.Join.HostParts
import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Top.Error4.Cut
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Lemmas.V4.Refused
import FictionetLayerIp.Groups.v4_report
import FictionetLayerIp.Groups.v4_refused
import Library

/-! # What `v4::report` and `v4::refused` answer

`v4::report` (`crates/layers/ip/src/v4.rs`) makes the ICMPv4 error about a datagram.
It sends none about a datagram RFC 1122 section 3.2.2 forbids one for, and none
that cannot leave (no first hop, no place among the messages owed); it takes a
token of the error rate only for an error that could leave (`ErrorLeaves`), and
sends that error, its quote cut to the MTU, when the rate lets it (`ReportAnswer`).

This is IP's one file that opens `v4.report`: `v4_report_runs` runs it,
`v4_report_commutes` moves it past a change to fields it does not read, and
`v4_report_keeps` says which fields it leaves. `v4_refused_runs` says when
`v4::refused` calls it, and with what. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerTop IpLayerMoves
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An ICMPv4 error about the datagram `d` with header `h`, which came as `cast`, may be sent
(RFC 1122 section 3.2.2) and can leave the host. -/
structure ErrorLeaves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cast : fictionet_interface_packets.LinkCast)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8) : Prop where
  ours : v4.Host.addressed4 mem host h.source h.destination cast = ok .Ours
  link : cast = .Unicast
  source_not_zero : h.source.val / 2 ^ 24 ≠ 0
  source_not_class_e : h.source.val / 2 ^ 28 ≠ 15
  first_fragment : h.fragment_offset = 0#u16
  not_error : h.protocol = v4.ICMP → h.header_len.val ≤ d.length ∧
    icmp4NoErrorAbout (wire (d.val.drop h.header_len.val)) = false
  hop : ∃ hop, Host.next_hop4_for mem host h.destination h.source 0#u8 = ok (some hop)
  room : host.icmp.len.val < host.icmp.count.val

/-- What `v4.report` of `error` does: nothing to the host unless the error can leave; then it
holds the error back when one more is over the rate, and else counts it and sends it, its quote cut to the MTU. -/
inductive ReportAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (h : fictionet_proto_ip.ipv4.Header)
    (d : Slice U8) (error : fictionet_proto_ip.icmp.Message) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  | silent (stays : ¬ ErrorLeaves mem host cast h d) :
      ReportAnswer mem host now cast h d error (ok host)
  | held {limit : icmp.Limit} (leaves : ErrorLeaves mem host cast h d) (bounded : limit.tokens.val ≤ 10)
      (counted : ∀ past, ErrorsCounted host.limit4 now.val past → ErrorsCounted limit now.val past ∧
        ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) :
      ReportAnswer mem host now cast h d error (ok { host with limit4 := limit })
  | sent {limit : icmp.Limit} {quote cut : Slice U8} (leaves : ErrorLeaves mem host cast h d)
      (bounded : limit.tokens.val ≤ 10)
      (counted : ∀ past, ErrorsCounted host.limit4 now.val past → ErrorsCounted limit now.val (past ++ [now.val]))
      (quoted : quote.val = d.val.take (min d.length (h.header_len.val + 8)))
      (fitted : v4.cut_to_fit host.config.mtu quote = ok cut) :
      ReportAnswer mem host now cast h d error
        (v4.send mem { host with limit4 := limit } (h.destination, h.source) error cut)

private theorem may_report4_answers (source : U32) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) :
    ∃ may, v4.may_report4 source cast link = ok may ∧
      (may = true ↔ cast = .Ours ∧ link = .Unicast ∧ source.val / 2 ^ 24 ≠ 0 ∧
        source.val / 2 ^ 28 ≠ 15) := by
  obtain ⟨net, shift24, net_eq⟩ := Library.ok_of_spec (show source >>> 24#i32 ⦃ r =>
    r.val = source.val / 2 ^ 24 ⦄ by step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨top, shift28, top_eq⟩ := Library.ok_of_spec (show source >>> 28#i32 ⦃ r =>
    r.val = source.val / 2 ^ 28 ⦄ by step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  have net_zero : net = 0#u32 ↔ source.val / 2 ^ 24 = 0 := by
    rw [← net_eq]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have top_e : top = 15#u32 ↔ source.val / 2 ^ 28 = 15 := by
    rw [← top_eq]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold v4.may_report4
  cases cast <;> cases link <;>
    simp [shift24, shift28, bind_ok, net_zero, top_e]

/-- The number of octets quoted. -/
private theorem quoted_len {d : Slice U8} {i quoted : Usize}
    (run : (if Slice.len d < i then ok (Slice.len d) else ok i) = ok quoted) :
    quoted.val = min d.length i.val := by
  have len : (Slice.len d).val = d.length := rfl
  split at run <;> rename_i less <;> rw [← Library.ok_inj run]
  · have : d.length < i.val := less
    omega
  · have : ¬ d.length < i.val := less
    omega

private theorem quote_val {d quote : Slice U8} {quoted : Usize} (bound : quoted.val ≤ d.length)
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) d
      { «end» := quoted } = ok quote) : quote.val = d.val.take quoted.val := by
  obtain ⟨same, run', value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := quoted } d bound)
  rw [Library.ok_inj (run.symm.trans run'), value]; simp [List.slice]

/-- The data after the header, when the header is no longer than the datagram, and what
`v4.is_icmp_error` says of it. -/
private theorem data_read {h : fictionet_proto_ip.ipv4.Header} {d : Slice U8}
    (inside : h.header_len.val ≤ d.length) : ∃ message,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) d
      { start := h.header_len } = ok message ∧
    v4.is_icmp_error message = ok (icmp4NoErrorAbout (wire (d.val.drop h.header_len.val))) := by
  obtain ⟨message, run, value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := h.header_len } d inside)
  exact ⟨message, run, by rw [v4_is_icmp_error_spec, value]⟩

/-- What one more error does to the count, from the answer of `icmp.Limit.take`. -/
private theorem counted_take {limit limit' : icmp.Limit} {now : U64} {token : Bool} {past : List Nat}
    (run : icmp.Limit.take limit now = ok (token, limit')) (counted : ErrorsCounted limit now.val past) :
    LimitTakePost limit past now token limit' := by
  obtain ⟨_, _, post⟩ := limit_take_spec limit past now counted.1 counted.2
  cases Library.ok_inj (post.run.symm.trans run)
  exact post

/-- `v4.report` runs when the calls it makes do. -/
theorem v4_report_runs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {h : fictionet_proto_ip.ipv4.Header}
    {d : Slice U8} (error : fictionet_proto_ip.icmp.Message) {kind : v4.Cast4}
    {hop : Option fictionet_core.addresses.Address}
    (classified : v4.Host.addressed4 mem host h.source h.destination cast = ok kind)
    (short : h.header_len.val ≤ 60)
    (reads : h.protocol = v4.ICMP → h.header_len.val ≤ d.length)
    (hopped : Host.next_hop4_for mem host h.destination h.source 0#u8 = ok hop)
    (bounded : host.limit4.tokens.val ≤ 10) :
    ReportAnswer mem host now cast h d error (v4.report mem host now cast h d error) := by
  obtain ⟨may, allowed, may_iff⟩ := may_report4_answers h.source kind cast
  obtain ⟨token, limit, limited, left⟩ := limit_take_ok host.limit4 now bounded
  unfold v4.report
  rw [classified, bind_ok, allowed, bind_ok]
  by_cases yes : may = true
  swap
  · rw [ite_eq_right yes]
    exact .silent fun leaves => yes (may_iff.mpr
      ⟨Library.ok_inj (classified.symm.trans leaves.ours), leaves.link, leaves.source_not_zero,
        leaves.source_not_class_e⟩)
  rw [ite_eq_left yes]
  obtain ⟨is_ours, link, not_zero, not_e⟩ := may_iff.mp yes
  by_cases later : (h.fragment_offset != 0#u16) = true
  · rw [ite_eq_left later]
    exact .silent fun leaves => by simp [leaves.first_fragment] at later
  rw [ite_eq_right later]
  have first : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by simpa using later)
  by_cases other : h.protocol = v4.ICMP → h.header_len.val ≤ d.length ∧
      icmp4NoErrorAbout (wire (d.val.drop h.header_len.val)) = false
  swap
  · obtain ⟨icmp, unread⟩ := Classical.not_imp.mp other
    obtain ⟨message, read, asked⟩ := data_read (reads icmp)
    have is_error : icmp4NoErrorAbout (wire (d.val.drop h.header_len.val)) = true :=
      Bool.eq_true_of_not_eq_false fun no => unread ⟨reads icmp, no⟩
    rw [ite_eq_left icmp, read, bind_ok, asked, bind_ok, ite_eq_left is_error]
    exact .silent fun leaves => other leaves.not_error
  have small : (60 : Nat) + 36 ≤ Usize.max := by scalar_tac
  obtain ⟨past, past_run, past_eq⟩ := Library.usize_add_ok h.header_len 8#usize (by
    show h.header_len.val + 8 ≤ _; omega)
  obtain ⟨quoted, quoted_run⟩ : ∃ quoted,
      (if Slice.len d < past then ok (Slice.len d) else ok past) = ok quoted := by
    split <;> exact ⟨_, rfl⟩
  have quoted_eq : quoted.val = min d.length (h.header_len.val + 8) := by
    rw [quoted_len quoted_run, past_eq]; rfl
  rcases Classical.em (h.protocol = v4.ICMP) with icmp | icmp
  on_goal 1 =>
    obtain ⟨message, read, asked⟩ := data_read (other icmp).1
    rw [(other icmp).2] at asked
    rw [ite_eq_left icmp, read, bind_ok, asked, bind_ok, ite_eq_right Bool.false_ne_true]
  on_goal 2 => rw [ite_eq_right icmp]
  all_goals
    dsimp only
    rw [past_run, bind_ok, quoted_run, bind_ok, hopped, bind_ok]
    cases hop with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine .silent fun leaves => ?_
      obtain ⟨_, some_hop⟩ := leaves.hop
      cases Library.ok_inj (hopped.symm.trans some_hop)
    | some hop =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    by_cases full : host.icmp.len >= host.icmp.count
    · rw [ite_eq_left full]
      exact .silent fun leaves => by
        have := leaves.room
        have : host.icmp.count.val ≤ host.icmp.len.val := full
        omega
    rw [ite_eq_right full, limited, bind_ok]
    simp only [Std.uncurry_apply_pair]
    have leaves : ErrorLeaves mem host cast h d :=
      { ours := is_ours ▸ classified, link := link, source_not_zero := not_zero, source_not_class_e := not_e,
        first_fragment := first, not_error := other,
        hop := ⟨hop, hopped⟩
        room := by have : ¬ host.icmp.count.val ≤ host.icmp.len.val := full; omega }
    cases token with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact .held leaves left fun _ before =>
        let after := counted_take limited before
        ⟨⟨(after.allowed_false rfl).1, after.last_tick.le⟩, (after.allowed_false rfl).2⟩
    | true =>
      obtain ⟨quote, quote_run⟩ : ∃ quote, core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) d { «end» := quoted } = ok quote :=
        (Library.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := quoted } d
          (by show quoted.val ≤ d.length; omega))).imp fun _ found => found.1
      obtain ⟨cut, fitted, _⟩ := IpLayerTop.cut_to_fit_runs host.config.mtu quote
      rw [ite_eq_left rfl, quote_run, bind_ok, fitted, bind_ok]
      exact .sent leaves left (fun _ before =>
        let after := counted_take limited before
        ⟨(after.allowed_true rfl).1, after.last_tick.le⟩) (by rw [quote_val (by omega) quote_run, quoted_eq]) fitted

/-- The code of the Destination Unreachable about a refusal (RFC 792). -/
abbrev unreachableCode : Refused → U8
  | .Protocol => 2#u8
  | .Port => 3#u8

/-- What `v4.refused` does about the octets `p`: nothing when they are no IPv4 datagram the host
reads, or hold an ICMP message; else it reports the datagram, without the octets behind it. -/
inductive RefusedAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  | unread (no : ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val))) :
      RefusedAnswer mem host now cast p why (ok host)
  | icmp (is_ : v4Protocol (wire p.val) = 1) : RefusedAnswer mem host now cast p why (ok host)
  | reported {h : fictionet_proto_ip.ipv4.Header} {d : Slice U8} (read : TakenPost p h)
      (other : h.protocol ≠ v4.ICMP) (datagram : wire d.val = datagram4 (wire p.val))
      (length : d.length = h.total_len.val) :
      RefusedAnswer mem host now cast p why
        (v4.report mem host now cast h d (.V4DestinationUnreachable (unreachableCode why) .Unused))

/-- `v4.refused` answers so. -/
theorem v4_refused_runs (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    RefusedAnswer mem host now cast p why (v4.refused mem host now cast p why) := by
  obtain ⟨found, run, read⟩ := Library.ok_of_spec (taken_spec p)
  unfold v4.refused
  rw [run, bind_ok]
  cases found with
  | none => exact .unread read
  | some h =>
    dsimp only
    by_cases icmp : h.protocol = v4.ICMP
    · rw [ite_eq_left icmp]
      exact .icmp (by rw [← read.protocol_eq, icmp]; unfold v4.ICMP; rfl)
    have inside : h.total_len.val ≤ p.length := by
      have := read.well_formed.fields.total_le_len
      rw [read.total_len_eq]
      simpa [Slice.length] using this
    obtain ⟨d, cut, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.total_len } p inside)
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := h.total_len } = ok d := cut
    have taken : d.val = p.val.take h.total_len.val := by rw [value]; simp [List.slice]
    have reported := RefusedAnswer.reported (mem := mem) (host := host) (now := now) (cast := cast) (why := why)
      (d := d) read icmp (by rw [taken, read.total_len_eq, wire_take]; rfl)
      (by simp only [Slice.length, taken, List.length_take]; exact Nat.min_eq_left inside)
    rw [ite_eq_right icmp]
    cases why <;> (simp only [bind_ok]; rw [cut, bind_ok]; exact reported)

/-- A change to fields `v4.report` neither reads nor writes may come before it or after it. -/
theorem v4_report_commutes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (change : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8) (error : fictionet_proto_ip.icmp.Message)
    (config : (change host).config = host.config) (owed : (change host).icmp = host.icmp)
    (rate : (change host).limit4 = host.limit4)
    (limits : ∀ limit, { change host with limit4 := limit } = change { host with limit4 := limit })
    (classifies : ∀ source destination link, v4.Host.addressed4 mem (change host) source destination link =
      v4.Host.addressed4 mem host source destination link)
    (hops : ∀ source destination tos, Host.next_hop4_for mem (change host) source destination tos =
      Host.next_hop4_for mem host source destination tos)
    (sends : ∀ limit ends quote, v4.send mem (change { host with limit4 := limit }) ends error quote =
      Std.bind (v4.send mem { host with limit4 := limit } ends error quote) fun after => ok (change after)) :
    v4.report mem (change host) now cast h d error =
      Std.bind (v4.report mem host now cast h d error) fun after => ok (change after) := by
  unfold v4.report
  simp only [limits]
  simp only [classifies, hops, config, owed, rate]
  frame_steps closing (sends _ _ _)

/-- A change that puts back only what `v4.report` writes changes nothing after it. -/
theorem v4_report_keeps {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (put : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8) (error : fictionet_proto_ip.icmp.Message)
    (untouched : put host = host)
    (limits : ∀ limit, put { host with limit4 := limit } = { host with limit4 := limit })
    (sends : ∀ limit ends quote, v4.send mem { host with limit4 := limit } ends error quote =
      Std.bind (v4.send mem { host with limit4 := limit } ends error quote) fun after => ok (put after)) :
    v4.report mem host now cast h d error =
      Std.bind (v4.report mem host now cast h d error) fun after => ok (put after) := by
  unfold v4.report
  simp only [Std.uncurry, Std.bind_assoc, bind_ok, IpLayerTop.ite_bind, untouched, limits]
  frame_steps closing (sends _ _ _)

/-- `v4.report` leaves the count of errors alone, or counts one more. -/
private theorem v4_report_counts {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cast : fictionet_interface_packets.LinkCast}
    {h : fictionet_proto_ip.ipv4.Header} {d : Slice U8} {error : fictionet_proto_ip.icmp.Message}
    {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {n : Nat}
    (run : v4.report mem host now cast h d error = ok host') (within : ErrorsWithin host.limit4 n) :
    ErrorsWithin host'.limit4 n ∨ ErrorsWithin host'.limit4 (n + 1) := by
  have took : ∀ {allowed limit}, icmp.Limit.take host.limit4 now = ok (allowed, limit) → ErrorsWithin limit (n + 1) := by
    intro _ _ taken
    obtain ⟨_, _, ran, tokens, spent, _⟩ := limit_take_spends host.limit4 now within.1
    cases Library.ok_inj (ran.symm.trans taken)
    exact ⟨tokens, by have := within.2; omega⟩
  revert run
  revert host'
  show ∀ r, _ = Result.ok r → _
  unfold v4.report
  answer_steps
  all_goals first
    | exact .inl within
    | exact .inr (took (by assumption))
    | (intro _ ran
       have same := v4_send_same_limit4 mem _ _ _ _ |>.symm.trans ran
       rw [ran, Std.bind_ok] at same
       rw [← Library.ok_inj same]
       exact .inr (took (by assumption)))

/-- `v4.refused` leaves the count of errors alone, or counts one more for an IPv4 packet that carries no ICMP message. -/
theorem v4_refused_counts {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {why : Refused} {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {n : Nat}
    (run : v4.refused mem host now cast p why = ok host') (within : ErrorsWithin host.limit4 n) :
    ErrorsWithin host'.limit4 n ∨
      (ErrorsWithin host'.limit4 (n + 1) ∧ WellFormed4 (wire p.val) ∧ v4Protocol (wire p.val) ≠ 1) := by
  have answer := v4_refused_runs mem host now cast p why
  generalize v4.refused mem host now cast p why = out at run answer
  cases answer with
  | unread | icmp => cases Library.ok_inj run; exact .inl within
  | reported read other =>
    refine (v4_report_counts run within).imp_right fun more => ⟨more, read.well_formed, ?_⟩
    rw [← read.protocol_eq]
    exact fun same => other (UScalar.eq_of_val_eq (by rw [IpEffect.v4_ICMP_eq]; exact same))

end IpLayerV4

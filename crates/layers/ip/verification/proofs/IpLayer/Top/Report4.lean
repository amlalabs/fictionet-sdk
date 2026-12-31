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
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.NativeReportRoom
import IpLayer.Lemmas.ReportRoomPost
import Library

/-! # What `v4::report` and `v4::refused` answer

`v4::report` (`crates/layers/ip/src/v4.rs`) makes the ICMPv4 error about a datagram.
It sends none about a datagram RFC 1122 section 3.2.2 forbids one for, and none
that cannot leave (no first hop, no place among the messages owed); it takes a
token of the error rate only for an error that could leave (`ErrorLeaves`) and does
not stay inside the host, and sends that error, its quote cut to the MTU, when the rate
lets it (`ReportAnswer`).

This is IP's one file that opens `v4.report`: `v4_report_runs` runs it, and
the result carries discarded heads before any newly owed error. `v4_refused_runs`
says when `v4::refused` calls it, and with what. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerTop IpLayerMoves IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The next hop of the error about a datagram with header `h`: the source itself when the host sent the datagram
to itself (`own`), else the next hop on the way to the source. -/
def ErrorHop (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (own : Bool) (h : fictionet_proto_ip.ipv4.Header)
    (hop : fictionet_core.addresses.Address) : Prop :=
  if own then hop = .V4 (core.num.U32.to_be_bytes h.source)
  else Host.next_hop4_for mem host h.destination h.source 0#u8 = ok (some hop)

/-- An ICMPv4 error about the datagram `d` with header `h`, which came as `cast`, or from the host itself when `own`,
may be sent (RFC 1122 section 3.2.2) and can leave the host. -/
structure ErrorLeaves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cast : fictionet_interface_packets.LinkCast) (own : Bool)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8) : Prop where
  ours : v4.Host.addressed4_from mem host h.source h.destination cast (own || host.config.loopback) = ok .Ours
  link : cast = .Unicast
  source_not_zero : h.source.val / 2 ^ 24 ≠ 0
  source_not_class_e : h.source.val / 2 ^ 28 ≠ 15
  first_fragment : h.fragment_offset = 0#u16
  not_error : h.protocol = v4.ICMP → h.header_len.val ≤ d.length ∧
    icmp4NoErrorAbout (wire (d.val.drop h.header_len.val)) = false
  hop : ∃ hop, ErrorHop mem host own h hop

/-- What `v4.report` of `error` does: nothing to the host unless the error can leave; then it
holds the error back when one more is over the rate, and else counts it and sends it, its quote cut to the MTU.
An error inside the host (`own`) is neither held back nor counted. -/
inductive ReportAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (h : fictionet_proto_ip.ipv4.Header)
    (d : Slice U8) (error : fictionet_proto_ip.icmp.Message)
    (cfg : HostConfig) (q : Whole.State) (t : Nat)
    (ready : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  | silent (stays : ¬ ErrorLeaves mem host cast own h d) :
      ReportAnswer mem host now cast own h d error cfg q t ready (ok host)
  | full {left : Whole.State} {drops : List StackBoundary.Frame} {settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      (leaves : ErrorLeaves mem host cast own h d)
      (room : ReportRoomPost mem cfg host q now t false settled left drops) (kept : ready settled left) :
      ReportAnswer mem host now cast own h d error cfg q t ready (ok settled)
  | held {left : Whole.State} {drops : List StackBoundary.Frame} {settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {limit : icmp.Limit}
      (leaves : ErrorLeaves mem host cast own h d) (out : own = false) (bounded : limit.tokens.val ≤ 10)
      (room : ReportRoomPost mem cfg host q now t true settled left drops) (kept : ready settled left)
      (counted : ∀ past, ErrorsCounted host.limit4 now.val past → ErrorsCounted limit now.val past ∧
        ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) :
      ReportAnswer mem host now cast own h d error cfg q t ready (ok { settled with limit4 := limit })
  | sent {left : Whole.State} {drops : List StackBoundary.Frame} {settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {limit : icmp.Limit}
      {whole cut : Slice U8} {most : U32} {hop : fictionet_core.addresses.Address}
      (leaves : ErrorLeaves mem host cast own h d)
      (way : ErrorHop mem host own h hop) (bounded : limit.tokens.val ≤ 10)
      (room : ReportRoomPost mem cfg host q now t true settled left drops) (kept : ready settled left)
      (counted : ∀ past, ErrorsCounted host.limit4 now.val past →
        ErrorsCounted limit now.val (if own then past else past ++ [now.val]))
      (still : own = true → limit = host.limit4)
      (cutSent : QuoteSent settled.config.mtu.val whole cut)
      (quoted : Quotes settled.config.mtu.val (wire d.val) whole)
      (path : Host.payload_max4 mem { settled with limit4 := limit } h.source = ok most)
      (fits : 8 + cut.length ≤ most.val) (within : 20 + most.val ≤ settled.config.mtu.val) :
      ReportAnswer mem host now cast own h d error cfg q t ready
        (v4.reply_to mem { settled with limit4 := limit } (h.destination, h.source) hop error cut)

/-- An error about a datagram that came by the link goes as `v4.send` sends it. -/
theorem ErrorHop.sends {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : fictionet_proto_ip.ipv4.Header}
    {hop : fictionet_core.addresses.Address} (same : settled = { host with icmp := settled.icmp })
        (way : ErrorHop mem host false h hop) (limit : icmp.Limit)
    (error : fictionet_proto_ip.icmp.Message) (cut : Slice U8) :
    v4.reply_to mem { settled with limit4 := limit } (h.destination, h.source) hop error cut =
      v4.send mem { settled with limit4 := limit } (h.destination, h.source) error cut := by
  have found : Host.next_hop4_for mem host h.destination h.source 0#u8 = ok (some hop) := way
  rw [same]
  unfold v4.send
  rw [Std.uncurry_apply_pair, IpLayerHost.next_hop4_for_reads mem (b := host) (by constructor <;> rfl), found, bind_ok]

/-- What the report says of the source: the host's own when it sent the datagram itself or is a loopback interface. -/
private theorem own_source (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (own : Bool) :
    (if own = true then ok (host, true) else ok (host, host.config.loopback)) =
      ok (host, own || host.config.loopback) := by
  cases own <;> rfl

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

/-- What `v4.report` asks of the rate of errors: for one inside the host nothing, else a token. -/
private theorem rate_asked (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (own : Bool)
    (bounded : host.limit4.tokens.val ≤ 10) :
    ∃ after allowed, (if own = true then ok (host, true) else do
        let (allowed, after) ← icmp.Limit.take host.limit4 now
        ok ({ host with limit4 := after }, allowed)) = ok ({ host with limit4 := after }, allowed) ∧ after.tokens.val ≤ 10 ∧
      (allowed = false → own = false ∧ ∀ past, ErrorsCounted host.limit4 now.val past →
        ErrorsCounted after now.val past ∧ ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) ∧
      (allowed = true → (∀ past, ErrorsCounted host.limit4 now.val past →
        ErrorsCounted after now.val (if own then past else past ++ [now.val])) ∧ (own = true → after = host.limit4)) := by
  cases own with
  | true => exact ⟨host.limit4, true, rfl, bounded, nofun, fun _ => ⟨fun _ counted => counted, fun _ => rfl⟩⟩
  | false =>
    obtain ⟨token, after, limited, left⟩ := limit_take_ok host.limit4 now bounded
    refine ⟨after, token, by simp only [Bool.false_eq_true, ↓reduceIte, limited, bind_ok, Std.uncurry_apply_pair], left,
      fun no => ⟨rfl, fun _ before => ?_⟩, fun yes => ⟨fun _ before => ?_, nofun⟩⟩ <;> have counted := counted_take limited before
    · exact ⟨⟨(counted.allowed_false no).1, counted.last_tick.le⟩, (counted.allowed_false no).2⟩
    · exact ⟨(counted.allowed_true yes).1, counted.last_tick.le⟩

private theorem sameLimit {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {q left : Whole.State}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {t : Nat} {room : Bool} {drops : List StackBoundary.Frame}
    (post : ReportRoomPost mem cfg host q now t room settled left drops) : settled.limit4 = host.limit4 :=
  congrArg (fun r => r.limit4) post.host_eq

/-- `v4.report` runs when the calls it makes do. -/
theorem v4_report_runs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {own : Bool} {h : fictionet_proto_ip.ipv4.Header}
    {cfg : HostConfig} {q : Whole.State} {t : Nat} {d : Slice U8}
    (error : fictionet_proto_ip.icmp.Message) {kind : v4.Cast4}
    {hop : Option fictionet_core.addresses.Address}
    (classified : v4.Host.addressed4_from mem host h.source h.destination cast (own || host.config.loopback) = ok kind)
    (mtu : 28 ≤ host.config.mtu.val)
    (reads : h.protocol = v4.ICMP → h.header_len.val ≤ d.length)
    (hopped : Host.next_hop4_for mem host h.destination h.source 0#u8 = ok hop)
    (bounded : host.limit4.tokens.val ≤ 10)
    {ready : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop}
    (checks : ErrorLeaves mem host cast own h d → ∃ room settled left drops,
      ReportRoomPost mem cfg host q now t room settled left drops ∧ ready settled left ∧
        PathRoom4 mem settled h.source) :
    ReportAnswer mem host now cast own h d error cfg q t ready (v4.report mem host now (cast, own) h d error) := by
  obtain ⟨may, allowed, may_iff⟩ := may_report4_answers h.source kind cast
  obtain ⟨way, ways, leads⟩ : ∃ way : Option fictionet_core.addresses.Address,
      (if own = true then ok (some (.V4 (core.num.U32.to_be_bytes h.source)))
        else Host.next_hop4_for mem host h.destination h.source 0#u8) = ok way ∧
      ∀ hop, ErrorHop mem host own h hop ↔ way = some hop := by
    cases own with
    | false =>
      exact ⟨hop, hopped, fun next => by
        show Host.next_hop4_for .. = _ ↔ _
        rw [hopped]
        exact ⟨Library.ok_inj, congrArg ok⟩⟩
    | true => exact ⟨_, rfl, fun next => ⟨fun is => congrArg some (Eq.symm is), fun is => (Option.some.inj is).symm⟩⟩
  have to_ : fictionet_core.addresses.Address.v4 h.source = ok (.V4 (core.num.U32.to_be_bytes h.source)) := by
    simp only [fictionet_core.addresses.Address.v4, lift, bind_ok]
  unfold v4.report
  rw [Std.uncurry_apply_pair, own_source, bind_ok, Std.uncurry_apply_pair, classified, bind_ok, allowed, bind_ok]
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
  rcases Classical.em (h.protocol = v4.ICMP) with icmp | icmp
  on_goal 1 =>
    obtain ⟨message, read, asked⟩ := data_read (other icmp).1
    rw [(other icmp).2] at asked
    rw [ite_eq_left icmp, read, bind_ok, asked, bind_ok, ite_eq_right Bool.false_ne_true]
  on_goal 2 => rw [ite_eq_right icmp]
  all_goals
    rw [to_, bind_ok, ways, bind_ok]
    cases way with
    | none =>
      exact .silent fun leaves => leaves.hop.elim fun hop leads_ => nomatch (leads hop).mp leads_
    | some hop =>
    dsimp only
    have leaves : ErrorLeaves mem host cast own h d :=
      { ours := is_ours ▸ classified, link := link, source_not_zero := not_zero,
        source_not_class_e := not_e, first_fragment := first, not_error := other, hop := ⟨hop, (leads hop).mpr rfl⟩ }
    obtain ⟨room, settled, _, _, post, kept, path⟩ := checks leaves
    rw [post.run, bind_ok]
    simp only [Std.uncurry_apply_pair]
    cases room with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact .full leaves post kept
    | true =>
      obtain ⟨limit, token, limited, left, held, sent⟩ := rate_asked settled now own (sameLimit post ▸ bounded)
      rw [ite_eq_left rfl, limited, bind_ok]
      simp only [Std.uncurry_apply_pair]
      rw [sameLimit post] at held sent
      cases token with
      | false => rw [ite_eq_right Bool.false_ne_true]; exact .held leaves (held rfl).1 left post kept (held rfl).2
      | true =>
        have settledMtu : 28 ≤ settled.config.mtu.val := by
          have same := congrArg (fun r => r.config) post.host_eq
          simpa only [same] using mtu
        obtain ⟨whole, cut, run, cutSent, quoted, _, chosen, fits, within⟩ :=
          cut_to_fit_quotes (host := { settled with limit4 := limit }) path settledMtu d
        rw [ite_eq_left rfl, run, bind_ok]
        exact .sent leaves ((leads hop).mpr rfl) left post kept (sent rfl).1 (sent rfl).2 cutSent quoted chosen fits within

/-- The code of the Destination Unreachable about a refusal (RFC 792). -/
abbrev unreachableCode : Refused → U8
  | .Protocol => 2#u8
  | .Port => 3#u8

/-- What `v4.refused` does about the octets `p`: nothing when they are no IPv4 datagram the host
reads, or hold an ICMP message; else it reports the datagram, without the octets behind it. -/
inductive RefusedAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  | unread (no : ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val))) :
      RefusedAnswer mem host now cast own p why (ok host)
  | icmp (is_ : v4Protocol (wire p.val) = 1) : RefusedAnswer mem host now cast own p why (ok host)
  | reported {h : fictionet_proto_ip.ipv4.Header} {d : Slice U8} (read : TakenPost p h)
      (other : h.protocol ≠ v4.ICMP) (datagram : wire d.val = datagram4 (wire p.val))
      (length : d.length = h.total_len.val) :
      RefusedAnswer mem host now cast own p why
        (v4.report mem host now (cast, own) h d (.V4DestinationUnreachable (unreachableCode why) .Unused))

/-- `v4.refused` answers so. -/
theorem v4_refused_runs (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused) :
    RefusedAnswer mem host now cast own p why (v4.refused mem host now cast own p why) := by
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
    have reported := RefusedAnswer.reported (mem := mem) (host := host) (now := now) (cast := cast) (own := own) (why := why)
      (d := d) read icmp (by rw [taken, read.total_len_eq, wire_take]; rfl)
      (by simp only [Slice.length, taken, List.length_take]; exact Nat.min_eq_left inside)
    rw [ite_eq_right icmp]
    cases why <;> (simp only [bind_ok]; rw [cut, bind_ok]; exact reported)

/-- `v4.report` leaves the count of errors alone, or counts one more, that leaves the host. -/
private theorem v4_report_counts {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cast : fictionet_interface_packets.LinkCast} {own : Bool}
    {h : fictionet_proto_ip.ipv4.Header} {d : Slice U8} {error : fictionet_proto_ip.icmp.Message}
    {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {n : Nat}
    (run : v4.report mem host now (cast, own) h d error = ok host') (within : ErrorsWithin host.limit4 n) :
    ErrorsWithin host'.limit4 n ∨ (own = false ∧ ErrorsWithin host'.limit4 (n + 1)) := by
  have took : ∀ {settled out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {allowed}, settled.limit4 = host.limit4 →
      (do let (allowed, after) ← icmp.Limit.take settled.limit4 now; ok ({ settled with limit4 := after }, allowed)) =
        ok (out, allowed) → ErrorsWithin out.limit4 (n + 1) := by
    intro _ _ _ stays taken
    obtain ⟨_, _, ran, tokens, spent, _⟩ := limit_take_spends host.limit4 now within.1
    rw [stays, ran, bind_ok] at taken
    cases Library.ok_inj taken
    exact ⟨tokens, by have := within.2; dsimp only; omega⟩
  revert run
  revert host'
  show ∀ r, _ = Result.ok r → _
  unfold v4.report
  simp only [Std.uncurry_apply_pair, own_source, bind_ok]
  cases own <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair] <;> answer_steps
  all_goals first
    | exact .inl within
    | have checked := room_for_answer_frame (mem := mem) (host := host) (now := now) (by assumption)
      have stays := congrArg (fun r => r.limit4) checked.1
      dsimp only at stays
      first
      | exact .inl (stays.symm ▸ within)
      | (have spent := took stays (by assumption); exact .inr ⟨trivial, spent⟩)
      | intro _ ran
        have same := v4_reply_to_same_limit4 mem _ _ _ _ _ |>.symm.trans ran
        rw [ran, Std.bind_ok] at same
        rw [← Library.ok_inj same]
        first
        | exact .inl (stays.symm ▸ within)
        | (have spent := took stays (by assumption); exact .inr ⟨trivial, spent⟩)

/-- `v4.refused` leaves the count of errors alone, or counts one more for an IPv4 packet from the link that carries no ICMP message.
-/
theorem v4_refused_counts {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cast : fictionet_interface_packets.LinkCast} {own : Bool}
    {p : Slice U8} {why : Refused} {host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {n : Nat}
    (run : v4.refused mem host now cast own p why = ok host') (within : ErrorsWithin host.limit4 n) :
    ErrorsWithin host'.limit4 n ∨
      (own = false ∧ ErrorsWithin host'.limit4 (n + 1) ∧ WellFormed4 (wire p.val) ∧ v4Protocol (wire p.val) ≠ 1) := by
  have answer := v4_refused_runs mem host now cast own p why
  generalize v4.refused mem host now cast own p why = out at run answer
  cases answer with
  | unread | icmp => cases Library.ok_inj run; exact .inl within
  | reported read other =>
    refine (v4_report_counts run within).imp_right fun more => ⟨more.1, more.2, read.well_formed, ?_⟩
    rw [← read.protocol_eq]
    exact fun same => other (UScalar.eq_of_val_eq (by rw [IpEffect.v4_ICMP_eq]; exact same))

end IpLayerV4

import IpLayer.Top.Runs.GroupHop4
import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Effect.Identification4
import IpLayer.Lemmas.EmitReport
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Top.Multicast.ReportsAt
import IpLayer.Top.FrameGone
import IpLayer.Top.Offered
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.ReasonedRun
import IpLayer.Top.Routed.SettleOwed

/-! # The packet that `prepare` offered goes, or is given up, on a host with any static routes

It is the first report of a group that is due, or with none due the first message owed. `RoutedAt.emits` and
`RoutedAt.gives_up` say by which event of the rules it leaves what the host has to send. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerId4 IpLayerReports IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

section Left

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {q : Whole.State} {frame : StackBoundary.Frame} {rest : List StackBoundary.Frame}
  {ident4 : id4.Identifications}

private theorem RoutedInv.popped (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (queue : q.owed = frame :: rest) {left ring}
    (less : left.Sublist rest) (owes : Owes mem ring left) (count : ring.count = s.host.icmp.count) (most : ring.most = s.host.icmp.most)
    (size : ring.size = s.host.icmp.size) (key : ident4.key = s.host.ident4.key)
    (sent6 : List (List UInt8 × List UInt8)) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, ident4 } }
      { q with owed := left, sent6 } :=
  routedInv_frame inv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .ident4] [.owed, .sent6]
    (by ip_frame_same [count, most, size]) (by ip_frame_same) (by
      routed_frame_rest
      case owed => exact owes
      case base.waits =>
        exact (taken_kept (by rw [queue]; exact (less.cons _).map _)).trans inv.waits
      case ident4Key => exact key.trans inv.ident4Key
      case owedWire => exact fun f member => inv.owedWire f (queue ▸ List.mem_cons_of_mem _ (less.subset member)))

/-- `Icmp::pop` drops the first message, with every later fragment of its datagram. -/
private theorem RoutedInv.pop (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (queue : q.owed = frame :: rest)
    (sent6 : List (List UInt8 × List UInt8)) :
    ∃ ring, icmp.Icmp.pop mem s.host.icmp = ok ring ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } { q with owed := rest.dropWhile laterFragment, sent6 } :=
  have ⟨ring, pop⟩ := pop_spec mem s.host.icmp frame rest (queue ▸ inv.owed)
  ⟨ring, pop.run, inv.popped queue (List.dropWhile_sublist _) pop.owes pop.count_eq pop.most_eq pop.size_eq rfl sent6⟩

/-- `Icmp::pop_into` writes the first message and drops it. -/
private theorem RoutedInv.pop_into (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (queue : q.owed = frame :: rest)
    {out : Slice U8} (size : out.length = frame.bytes.length) (key : ident4.key = s.host.ident4.key)
    (sent6 : List (List UInt8 × List UInt8)) :
    ∃ ring out', icmp.Icmp.pop_into mem s.host.icmp out = ok (ring, out') ∧ wire out'.val = frame.bytes ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, ident4 } }
        { q with owed := rest, sent6 } :=
  have ⟨ring, out', pop⟩ := pop_into_spec mem inv.memLaws s.host.icmp frame rest out (queue ▸ inv.owed) size
  ⟨ring, out', pop.run, pop.out_wire, inv.popped queue (.refl _) pop.owes pop.count_eq pop.most_eq pop.size_eq key sent6⟩

/-- A report is gone from those due. -/
private theorem RoutedInv.report_left (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (left : reports.GroupReports)
    (sent6 : List (List UInt8 × List UInt8)) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with reports := left } } { q with sent6 } :=
  routedInv_frame inv [.reports] [.sent6] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)

end Left

variable {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {head : layer.Header (Frame U32)}

private theorem RoutedAt.mtu_eq (at_ : RoutedAt mem c₀ h s st) : c₀.mtu.val = h.config.mtu.val :=
  congrArg HostConfig.mtu4 at_.host

/-- With a report due, that of the first group call is offered, made for the addresses held now. -/
private theorem RoutedAt.first_report (at_ : RoutedAt mem c₀ h s st) (dues : ReportsAt s.host st.due)
    (offered : Offered mem s.host head) (some_ : s.host.reports.len ≠ 0#usize) :
    ∃ report left, reports.GroupReports.first s.host.reports = ok (some report) ∧
      reports.GroupReports.drop_first s.host.reports = ok left ∧ (callOf report).Reportable ∧
      let f := (callOf report).frameFrom h.addresses4 h.addresses6.held
      HeaderOf head f ∧ st.ReportsFirst (callOf report) f st.due.tail ∧ f.bytes.length ≤ h.config.mtu.val := by
  obtain ⟨report, first, next⟩ := IpLayerMulticast.first_due some_
  obtain ⟨left, drop, -⟩ := IpLayerMulticast.drop_first_spec dues.tables.places
  cases Library.ok_inj ((IpEffect.host_front_report first).symm.trans (offered.front at_.inv.memLaws))
  rw [dues.reports] at next
  have inside := List.mem_of_mem_head? next
  have len := (IpLayerMulticast.octetsFrom_length report h.addresses4 h.addresses6.held).symm
  refine ⟨report, left, first, drop, dues.reportable inside,
    ⟨len, (IpEffect.report_header_bytes report).trans len, congrArg addrOf (IpLayerMulticast.reportHop_eq report), rfl⟩,
    ⟨(List.cons_head?_tail next).symm, _, at_.inv.six.held, by rw [at_.addresses4]⟩, ?_⟩
  have fits := dues.fits (by have := at_.inv.cfgOk.mtu_ge; rw [at_.inv.cfgEq]; split at this <;> omega) h.addresses4 h.addresses6.held inside
  rwa [at_.inv.cfgEq] at fits

/-- The packet offered fits the link. It is a message owed, or the report of a group call, which has 76 octets at most. -/
theorem RoutedAt.offered_frame (at_ : RoutedAt mem c₀ h s st) (dues : ReportsAt s.host st.due)
    (offered : Offered mem s.host head) :
    ∃ f, HeaderOf head f ∧ f.bytes.length ≤ h.config.mtu.val ∧
      (f ∈ st.q.owed ∨ ∃ call ∈ st.due, ReportOf call f ∧ f.bytes.length ≤ 76) := by
  by_cases quiet : s.host.reports.len = 0#usize
  · obtain ⟨f, rest, owed, asked⟩ := offered.message at_.inv.memLaws quiet at_.inv.owed
    have inside : f ∈ st.q.owed := owed ▸ .head _
    exact ⟨f, asked, (at_.inv.owedWire f inside).1, .inl inside⟩
  · obtain ⟨report, _, _, _, reportable, asked, due, fits⟩ := at_.first_report dues offered quiet
    refine ⟨_, asked, fits, .inr ⟨_, due.1 ▸ List.mem_cons_self, ⟨reportable, _, _, rfl⟩,
      (IpLayerMulticast.octetsFrom_length report _ _).trans_le ?_⟩⟩
    cases report <;> simp [IpEffect.reportLen]

/-- What an event that lets the first packet go, or gives it up, leaves: the packet is gone from what the host has to send. -/
private structure Left (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (ev : IpEvolvedEv) (q : Whole.State) : Prop where
  step : ReasonedStep c₀ st (.evolved ev) { st with q, due := st.due.tail }
  ids : RoutedIds c₀ st (hostIds s.host) (.evolved ev) { st with q, due := st.due.tail } (hostIds s'.host)
  at_ : RoutedAt mem c₀ h s' { st with q, due := st.due.tail }
  rest : q = { st.q with owed := q.owed, sent6 := q.sent6 }

private theorem RoutedAt.emits_first (at_ : RoutedAt mem c₀ h s st) (dues : ReportsAt s.host st.due)
    (offered : Offered mem s.host head) (now : U64) {out : Slice U8} (size : out.length = head.len.val)
    (fits6 : ∀ f rest, st.q.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 f.bytes)) :
    ∃ s' out' f ev q, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem s now out = ok (s', out') ∧
      HeaderOf head f ∧ wire out'.val = f.bytes ∧
      (st.due = [] ∧ ev = .configuredOut s'.host.now.val f ∧ (∃ rest, st.q.owed = f :: rest) ∨
        ∃ call rest, st.due = call :: rest ∧ ev = .groupOut s'.host.now.val call f ∧ ReportOf call f) ∧
        Left mem c₀ h s s' st ev q := by
  have alive : 0 < (st.hostConfig c₀).mdl := at_.host ▸ hostOf_mdl_pos ..
  by_cases quiet : s.host.reports.len = 0#usize
  · obtain ⟨f, rest, owed, asked⟩ := offered.message at_.inv.memLaws quiet at_.inv.owed
    obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
    obtain ⟨ticked, rfl, clock⟩ := at_.ticked tick.run
    obtain ⟨life, lifetime, lasts⟩ := identification_lifetime_spec mem { s.host with now := eff }
    obtain ⟨ident4, hold, key, same, held⟩ := left_spec s.host.ident4 eff life
    obtain ⟨_, out', pop, octets, popped⟩ := ticked.inv.pop_into owed (size.trans asked.len) key _
    have wire_ := at_.inv.owedWire f (owed ▸ .head _)
    have none_ : st.due.tail = st.due := by rw [dues.none_due quiet]; rfl
    refine ⟨_, out', f, .configuredOut eff.val f, _, ?_, asked, octets, .inl ⟨dues.none_due quiet, rfl, rest, owed⟩,
      ⟨⟨⟨rest, owed, at_.mtu_eq ▸ wire_.1, wire_.2.1, at_.inv.owed.sameWay, fits6 f rest owed, by rw [none_]⟩,
        IpEvolvedEv.noEnd4 rfl⟩,
        trivial, .of_no_more (by rw [owed]; exact Nat.le_succ _)⟩, ?_,
      { ticked with inv := popped }, rfl⟩
    · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit
      rw [tick.run]
      simp only [Std.uncurry_apply_pair, IpEffect.first_none quiet, lifetime, hold, pop, bind_ok]
    · refine ⟨clock.ge.trans' (Nat.le_max_right _ _), same, held.ge.trans' (Nat.le_max_left _ _), fun t _ d member => ?_⟩
      obtain ⟨_, -, sent⟩ := List.mem_map.mp member
      cases sent
      refine ⟨rfl, alive, held.ge.trans' ((Nat.le_max_right _ _).trans' (min_le_min_right _ (Nat.add_le_add_left ?_ _)))⟩
      rw [at_.host, lasts, at_.inv.cfgEq]
      exact le_rfl
  · obtain ⟨report, left, first, drop, reportable, asked, due, fits⟩ := at_.first_report dues offered quiet
    obtain ⟨_, read4, len4, take4⟩ := at_.inv.addr4
    obtain ⟨_, read6, len6, take6⟩ := at_.inv.addr6
    have len := IpLayerMulticast.octetsFrom_length report h.addresses4 h.addresses6.held
    obtain ⟨eff, out', clock, ran, wrote⟩ :=
      emit_report first drop reportable read4 len4 read6 len6 now ((size.trans asked.len).trans len)
    rw [take4, take6] at wrote
    have below := at_.inv.nowBelowMax
    have later := at_.inv.withNow (now := eff) (by omega) (by omega)
    exact ⟨_, out', _, .groupOut eff.val _ _, _, ran, asked, wrote, .inr ⟨_, _, due.1, rfl, reportable, _, _, rfl⟩,
      ⟨⟨⟨_, due, at_.mtu_eq ▸ fits, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more le_rfl⟩,
      ⟨⟨clock.ge.trans' (Nat.le_max_left _ _), rfl, rfl⟩, rfl, alive⟩,
      { at_ with inv := later.report_left left _ }, rfl⟩

/-- **`emit`** writes the packet that `prepare` offered: a message owed, or the report of a group. The clock moves to the time
of the call, and the learned path MTUs age. -/
theorem RoutedAt.emits (at_ : RoutedAt mem c₀ h s st) (dues : ReportsAt s.host st.due)
    (offered : Offered mem s.host head) (now : U64) {out : Slice U8} (size : out.length = head.len.val)
    (fits6 : ∀ f rest, st.q.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 f.bytes)) :
    ∃ s' out' f ev keep4 keep6 q,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem s now out = ok (s', out') ∧
      HeaderOf head f ∧ wire out'.val = f.bytes ∧
      (st.due = [] ∧ ev = .configuredOut s'.host.now.val f ∧ (∃ rest, st.q.owed = f :: rest) ∨
        ∃ call rest, st.due = call :: rest ∧ ev = .groupOut s'.host.now.val call f ∧ ReportOf call f) ∧
      ReasonedRun c₀ st (hostIds s.host) [.evolved ev, .evolved (.normal (.age s'.host.now.val keep4 keep6))]
        { st with q, due := st.due.tail } (hostIds s'.host) ∧
      RoutedAt mem c₀ h s' { st with q, due := st.due.tail } ∧
      q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧ q.aged = s'.host.now.val := by
  obtain ⟨s', out', f, ev, q, ran, asked, octets, sent, left⟩ := at_.emits_first dues offered now size fits6
  obtain ⟨keep4, keep6, qa, aged, after, same⟩ := left.at_.age left.at_.inv.agedLe le_rfl
  have step : ReasonedStep c₀ { st with q, due := st.due.tail } (.evolved (.normal (.age s'.host.now.val keep4 keep6)))
      { st with q := qa, due := st.due.tail } :=
    ⟨⟨IpEvolvedStep.normal (by not_sets_host) qa id aged, IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more (by rw [same])⟩
  exact ⟨s', out', f, ev, keep4, keep6, qa, ran, asked, octets, sent, (CountedRun.one left.step left.ids).snoc step (.still rfl),
    after, by rw [same, left.rest], by rw [same, left.rest], by rw [same, left.rest], by rw [same]⟩

/-- **`unsent`** gives up the packet that `prepare` offered. -/
theorem RoutedAt.gives_up (at_ : RoutedAt mem c₀ h s st) (dues : ReportsAt s.host st.due)
    (offered : Offered mem s.host head) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ s' f ev q, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem s now why = ok s' ∧
      HeaderOf head f ∧
      (st.due = [] ∧ ev = .configuredOutUnsent f (RfcFormIpReading.ipSendRefusalOf why) ∧ (∃ rest, st.q.owed = f :: rest) ∨
        ∃ call rest, st.due = call :: rest ∧ ev = .groupOutUnsent call f (RfcFormIpReading.ipSendRefusalOf why) ∧
          ReportOf call f) ∧
      ReasonedRun c₀ st (hostIds s.host) [.evolved ev] { st with q, due := st.due.tail } (hostIds s'.host) ∧
      RoutedAt mem c₀ h s' { st with q, due := st.due.tail } ∧
      q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧ q.aged = st.q.aged := by
  by_cases quiet : s.host.reports.len = 0#usize
  · obtain ⟨f, rest, owed, asked⟩ := offered.message at_.inv.memLaws quiet at_.inv.owed
    obtain ⟨icmp', pop, popped⟩ := at_.inv.pop owed st.q.sent6
    have wire_ := at_.inv.owedWire f (owed ▸ .head _)
    have none_ : st.due.tail = st.due := by rw [dues.none_due quiet]; rfl
    refine ⟨{ s with host := { s.host with icmp := icmp' } }, f, .configuredOutUnsent f _,
      { st.q with owed := rest.dropWhile laterFragment }, ?_, asked, .inl ⟨dues.none_due quiet, rfl, rest, owed⟩,
      .one ⟨⟨⟨rest, owed, at_.mtu_eq ▸ wire_.1, wire_.2.1, by rw [none_]⟩, IpEvolvedEv.noEnd4 rfl⟩, trivial,
        .of_no_more (by rw [owed]; exact (List.dropWhile_suffix _).length_le.trans (Nat.le_succ _))⟩ (hostIds_idle rfl le_rfl),
      { at_ with inv := popped }, rfl, rfl, rfl, rfl⟩
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent
    simp [quiet, pop]
  · obtain ⟨report, left, first, drop, reportable, asked, due, -⟩ := at_.first_report dues offered quiet
    refine ⟨{ s with host := { s.host with reports := left } }, _, .groupOutUnsent _ _ _, st.q, ?_, asked,
      .inr ⟨_, _, due.1, rfl, reportable, _, _, rfl⟩,
      .one ⟨⟨⟨_, due, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more le_rfl⟩ (hostIds_idle rfl le_rfl),
      { at_ with inv := at_.inv.report_left left st.q.sent6 }, rfl, rfl, rfl, rfl⟩
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent
    simp [quiet, drop]

end IpLayerTop

import IpLayer.Top.Inside.AtCall
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Inside.Writes4
import IpLayer.Top.Inside.Writes6
import IpLayer.Top.Settings.CallsAt

/-! # IP writes the datagram for the host itself that it gave a header -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {st : IpEvolvedState}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {now : U64}
  {head : layer.Header (Frame U32)} {out : Slice U8}

/-- When the clock is at the time `call` of the call, and the rules are in `st'`, IP writes the datagram for the host itself that it
gave the header `head`. Only a UDP datagram has options. -/
private theorem RoutedAt.wraps_inside (at_ : RoutedAt mem c₀ h s st) {st' : IpEvolvedState} {call : U64}
    (after : RoutedAt mem c₀ h { s with host := { s.host with now := call } } st')
    (settled : st.tried4 ≠ [] ∨ st.tried6 ≠ [] → s.host.now = call)
    (aged : st'.q.aged = call.val) (there : st'.clock now = call.val)
    (header : Ip.header_inside mem s rq = ok (.Now head)) (self : st'.ToSelf c₀ call.val (addrOf rq.destination))
    (bare : rq.protocol.val ≠ 17 → rq.options.len = 0#u8)
    (size : out.length = head.requested.bytes.val) :
    (∃ host out' ev q,
      WrittenInside mem c₀ h st' { s with host := { s.host with now := call } } rq now head.len.val out host out' ev q) ∧
      st'.ToSelf c₀ call.val (addrOf rq.source) := by
  have whole := (header_inside_size header).1
  have own_ (own : Host.takes_local mem s.host rq.source = ok true) : st'.ToSelf c₀ call.val (addrOf rq.source) :=
    have ⟨_, ran, is⟩ := at_.own_at_call after settled rq.source
    is.mp (Library.ok_inj (ran.symm.trans own))
  rw [whole.whole] at size
  cases to_ : rq.destination with
  | V4 da =>
    obtain ⟨_, _, _, reads, args, from_, own, most, sized⟩ := at_.inside_arguments4 after settled to_ header nofun
    have twenty : head.len.val = 20 := by
      rcases whole.family with ⟨_, _, _, _, is⟩ | ⟨_, _, six, -⟩
      · exact is
      · cases to_.symm.trans six
    have room := sized.fits
    rw [twenty] at size ⊢
    refine ⟨after.writes_inside4 aged there args reads from_ self bare size (by omega),
      own_ (own.resolve_right fun all => ?_)⟩
    have single := after.self_single4 (d := core.num.U32.from_be_bytes da) (by rwa [u32_from_be_bytes_wire, ← addrOf, ← to_])
    rw [all] at single
    exact absurd single (by decide)
  | V6 da =>
    obtain ⟨_, _, _, reads, args, from_, own, most, sized⟩ := at_.inside_arguments6 after settled to_ header nofun nofun
    have forty : head.len.val = 40 := by
      rcases whole.family with ⟨_, _, four, -⟩ | ⟨_, _, _, _, is⟩
      · cases to_.symm.trans four
      · exact is
    have room := sized.fits
    rw [forty] at size ⊢
    exact ⟨after.writes_inside6 aged there args reads from_ self size (by omega), own_ own⟩

/-- **IP writes a datagram for the host itself** that it gave a header: what follows the options stays where it is, and the datagram goes
whole, at the time of the call, to which the learned path MTUs age first. Its source is an address of the host as well.
`settled`: IP's clock is already there when it has a route. `bare`: only a UDP datagram has options. -/
theorem CallsAt.wraps_inside (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (settled : st.tried4 ≠ [] ∨ st.tried6 ≠ [] → st.q.aged = st.clock now)
    (header : Ip.header_inside mem s rq = ok (.Now head)) (self : st.ToSelf c₀ (st.clock now) (addrOf rq.destination))
    (bare : rq.protocol.val ≠ 17 → rq.options.len = 0#u8)
    (size : out.length = head.requested.bytes.val) :
    ∃ host out' at_ keep4 keep6 ev q i, let st' := { st with q }
      Host.wrap_inside mem s.host now rq out = ok (host, out') ∧
      out'.length = out.length ∧
      out'.val.drop (head.len.val + rq.options.len.val) = out.val.drop (head.len.val + rq.options.len.val) ∧
      at_.val = st.clock now ∧ SendsWhole (st.clock now) rq (wire (out.val.drop head.len.val)) (wire out'.val) ev ∧
      PlainFor rq (wire out'.val) ∧
      RoutedIdsRun c₀ st k.ids
        [.evolved (.normal (.age (st.clock now) keep4 keep6)), .inHost (st.clock now) ev (st.takenFrom c₀ at_ rq)] st' i ∧
      CallsAt mem c₀ limits h { k with ids := i, offered := none } { s with host } st' ∧
      q.aged = st.clock now ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧ q.owed = st.q.owed ∧
      st.ToSelf c₀ (st.clock now) (addrOf rq.source) := by
  obtain ⟨call, is, clock⟩ := here.clock now
  rw [clock] at settled self ⊢
  have forward : s.host.now.val ≤ call.val := is ▸ Nat.le_max_right ..
  have small : call.val < U64.max := by
    have := here.at_.inv.nowBelowMax
    rw [Machines.callNow_val] at is
    omega
  obtain ⟨keep4, keep6, q, step, at_, rest⟩ := (here.at_.with_now forward small).age (here.aged.trans_le forward) le_rfl
  have aged : q.aged = call.val := by rw [rest]
  have ages : IpNativeRoutedStep c₀ st (.evolved (.normal (.age call.val keep4 keep6))) { st with q } :=
    ⟨IpEvolvedStep.normal (by not_sets_host) q id step, IpEvolvedEv.noEnd4 rfl⟩
  have same := (ages.same_host rfl).self call.val
  obtain ⟨⟨host, out', ev, q', wrote⟩, back⟩ := here.at_.wraps_inside (now := now) at_
    (fun routes => UScalar.eq_of_val_eq (here.aged.symm.trans (settled routes)))
    aged (by rw [IpEvolvedState.clock, aged, is]; omega) header ((same _).mpr self) bare size
  have run : Host.wrap mem s.host now (wholeInside rq) out = ok (host, out') :=
    (host_wrap_at_clock is _ out).symm.trans (wrap_of_inside wrote.run)
  have fit := IpEffect.wrap_fit (wrap_iff.mpr ⟨host, rfl, run⟩)
  have groups := fit.settled.groupsRead
  let read (q : Whole.State) := (q.six, q.reasm, q.owed)
  have sent := congrArg read wrote.kept
  have before := congrArg read rest
  obtain ⟨six, reasm, owed⟩ : _ ∧ _ ∧ _ := by simpa only [read, Prod.mk.injEq] using sent.trans before
  have time : q'.aged = call.val := by rw [wrote.kept]; exact aged
  have taken : ({ st with q } : IpEvolvedState).takenFrom c₀ call rq = st.takenFrom c₀ call rq := by
    simp only [IpEvolvedState.takenFrom, IpEvolvedState.takes4, IpEvolvedState.takes6, IpEvolvedState.holds4,
      at_.host, here.at_.host, show q.six = st.q.six by rw [rest]]
    rfl
  have idle := hostIds_idle (host := s.host) (host' := { s.host with now := call }) rfl forward
  exact ⟨host, out', call, keep4, keep6, ev, q', hostIds host, wrap_inside_eq.trans run, wrote.length, wrote.payload,
    rfl, wrote.event, wrote.plain,
    here.ids ▸ (CountedRun.one ages (.silent rfl idle)).snoc (taken ▸ wrote.step) (taken ▸ wrote.ids),
    here.wait ▸ here.moved wrote.left (by rw [show host.reports = s.host.reports from congrArg (·.2.2.2.2.2) groups]; exact fit)
      (here.reports.kept groups) six (time.trans (congrArg _ wrote.clock).symm)
      (by rw [time, here.aged]; exact forward) (wrote.redirect.trans here.redirect),
    time, six, reasm, owed, (same _).mp back⟩

end IpLayerTop

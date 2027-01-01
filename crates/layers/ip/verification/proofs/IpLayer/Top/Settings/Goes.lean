import IpLayer.Top.FrameGone
import IpLayer.Top.Multicast.ReportsKept
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.Sends
import IpLayer.Top.SendKeeps
import IpLayer.Top.SendKeepsRouting
import IpLayer.Top.Settings.CallsAt

/-! # The packet `prepare` offered goes, or does not -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState} {head : layer.Header (Frame U32)}

/-- **The packet offered goes**: the report of the first call due, or the first message owed. -/
theorem CallsAt.emit (here : CallsAt mem c₀ limits h k s st) (offered : k.offered = some head) (now : U64) {out : Slice U8}
    (size : out.length = head.len.val)
    (fits6 : ∀ f rest, st.q.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 f.bytes)) :
    ∃ s' out' f ev keep4 keep6 q i', let st' := { st with q, due := st.due.tail }
      (ipCompletionNativeLayer mem).LayerInst.emit s now out = ok (s', out') ∧ HeaderOf head f ∧ wire out'.val = f.bytes ∧
      (st.due = [] ∧ ev = .configuredOut (st.clock now) f ∧ (∃ rest, st.q.owed = f :: rest) ∨
        ∃ call rest, st.due = call :: rest ∧ ev = .groupOut (st.clock now) call f ∧ ReportOf call f) ∧
      ReasonedRun c₀ st k.ids [.evolved ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q.aged = st.clock now ∧ q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm := by
  obtain ⟨s', out', f, ev, keep4, keep6, q, run, asked, octets, sent, steps, at_, routes, six, reasm, aged⟩ :=
    here.at_.emits here.reports (here.offered head offered) now size fits6
  have clock : s'.host.now.val = st.clock now := by
    rw [(emit_keeps run).1, IpEvolvedState.clock, here.aged, callNow_val, Nat.max_comm]
  rw [clock] at sent steps aged
  have moved := here.moved at_ (IpEffect.emit_fit (mem := mem) run) (here.reports.emitted run) six (aged.trans clock.symm)
    (aged ▸ Nat.le_max_right ..) (by rw [redirOf_of_routing (emit_keeps_routing run).routing, here.redirect])
  have waits : waitOf s' = k.wait := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := IpEffect.emit_writes run
    exact here.wait.symm
  exact ⟨s', out', f, ev, keep4, keep6, q, _, run, asked, octets, sent, here.ids ▸ steps, waits ▸ moved, aged, routes, six,
    reasm⟩

/-- **The packet offered** is a message that IP owes, or the report of a group call, an IGMP or MLD message of at most 76 octets. -/
theorem CallsAt.offers (here : CallsAt mem c₀ limits h k s st) (offered : k.offered = some head) :
    ∃ f, HeaderOf head f ∧ f.bytes.length ≤ 65535 ∧
      (f ∈ st.q.owed ∨ ∃ call ∈ st.due, ReportOf call f ∧ f.bytes.length ≤ 76) :=
  let ⟨f, asked, short, owed⟩ := here.at_.offered_frame here.reports (here.offered head offered)
  ⟨f, asked, short.trans here.at_.inv.cfgOk.mtu_le, owed⟩

/-- **The packet offered does not go**, for the reason the layer below gives. -/
theorem CallsAt.unsent (here : CallsAt mem c₀ limits h k s st) (offered : k.offered = some head) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ s' f ev q i', let st' := { st with q, due := st.due.tail }
      (ipCompletionNativeLayer mem).LayerInst.unsent s now why = ok s' ∧ HeaderOf head f ∧
      (st.due = [] ∧ ev = .configuredOutUnsent f (RfcFormIpReading.ipSendRefusalOf why) ∧ (∃ rest, st.q.owed = f :: rest) ∨
        ∃ call rest, st.due = call :: rest ∧ ev = .groupOutUnsent call f (RfcFormIpReading.ipSendRefusalOf why) ∧
          ReportOf call f) ∧
      ReasonedRun c₀ st k.ids [.evolved ev] st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q.aged = st.q.aged ∧ q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm := by
  obtain ⟨s', f, ev, q, run, asked, sent, steps, at_, routes, six, reasm, aged⟩ :=
    here.at_.gives_up here.reports (here.offered head offered) now why
  have moved := here.moved (redirect := k.redirect) at_ (IpEffect.unsent_fit (mem := mem) (now := now) (why := why) run)
    (here.reports.given_up (now := now) (why := why) run) six
  obtain ⟨clock, redirect, waits⟩ : s'.host.now = s.host.now ∧ redirOf s'.host = k.redirect ∧ waitOf s' = k.wait := by
    obtain ⟨_, _, rfl⟩ := IpEffect.unsent_writes (now := now) (why := why) run
    exact ⟨rfl, here.redirect, here.wait.symm⟩
  exact ⟨s', f, ev, q, _, run, asked, sent, here.ids ▸ steps,
    waits ▸ moved (by rw [aged, here.aged, clock]) aged.ge redirect, aged, routes, six, reasm⟩

end IpLayerTop

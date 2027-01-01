import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Settings.Goes
import IpLayer.Top.Settings.Waits
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare

/-! # The message that IP offered goes, or does not, on its log -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerHost IpLayerQueue IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop} {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {hd : layer.Header (Frame U32)}

/-- **The message offered goes**, and the log goes on by it and the age of that moment. -/
theorem IpNativeOffers.emits (offers : IpNativeOffers c₀ e4₀ g4 g6 six₀ ctor s l h hd) (now : U64) {out : Slice U8}
    (size : out.length = hd.len.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes im).LayerInst.emit s now out = ok (s', out') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ev now' keep4 keep6,
        es = [.evolved ev, .evolved (.normal (.age now' keep4 keep6))] ∧
          (ev = .configuredOut now' f ∧ f ∈ frames ∨ ∃ call, ev = .groupOut now' call f ∧ ReportOf call f) := by
  intro r
  obtain ⟨_, _, _, st, atSt, here, counted, offered, fits⟩ := offers
  obtain ⟨s', out', f, ev, keep4, keep6, _, _, ran, asked, octets, sent, steps, after, aged, -⟩ :=
    here.emit offered now size fits
  have run := steps.mono And.left
  have down : RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame f) := by
    change f = _
    cases f
    simp only [ipAddrOf_eq, IpLayerTop.ipWire_eq_wire, asked.hop, asked.tos, octets]
  have first : ∀ {frames}, Owes (ipMem im) s.host.icmp frames →
      ev = .configuredOut (st.clock now) f ∧ f ∈ frames ∨ ∃ call, ev = .groupOut (st.clock now) call f ∧ ReportOf call f :=
    fun owes => sent.imp (fun ⟨_, is, _, queue⟩ => ⟨is, owes.unique atSt.inv.owed ▸ queue ▸ .head _⟩)
      fun ⟨call, _, _, is⟩ => ⟨call, is⟩
  have each : ∀ e ∈ [.evolved ev, .evolved (.normal (.age (st.clock now) keep4 keep6))], ipMovesTo c₀ e = some (st.clock now) :=
    List.forall_mem_cons.mpr ⟨by rcases sent with ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl, List.forall_mem_singleton.mpr rfl⟩
  have timed := atSt.at_time each
  rcases sent with ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
  · have reached := atSt.goes_quietly (xs := [.down (.unit hd.requested out'.val)]) here counted after run
      ⟨rfl, rfl, .nil, .cons down .nil⟩ (aged.trans (atSt.timed nofun each)) (atSt.control.after run.runs)
      (atSt.passed.append (by simp)) (loopback := runs_same_loopback run.runs)
    exact ⟨s', out', _, ran, ⟨_, _, _, _, _, _, reached⟩, by simp [IpEvQuiet, StackAccept.insideOnly], ipOwnClock_at timed,
      atSt.onTime reached timed, fun owes => ⟨f, _, _, _, _, rfl, first owes⟩⟩

/-- **The message offered does not go**, and the log goes on by that. -/
theorem IpNativeOffers.gives_up (offers : IpNativeOffers c₀ e4₀ g4 g6 six₀ ctor s l h hd) (now : U64) (why : SendRefusal) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.unsent s now why = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.down (.request hd.requested), .unsent why]) ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ev, es = [.evolved ev] ∧
        ((∃ why', ev = .configuredOutUnsent f why' ∧ f ∈ frames) ∨ ∃ call why', ev = .groupOutUnsent call f why' ∧ ReportOf call f) := by
  intro r
  obtain ⟨_, _, _, st, atSt, here, counted, offered, -⟩ := offers
  obtain ⟨s', f, ev, _, _, ran, asked, sent, steps, after, aged, -⟩ := here.unsent offered now why
  have run := steps.mono And.left
  have down : RfcFormIpReading.ipReading.down (.request hd.requested) (.request f.nextHop f.bytes.length f.tos) := by
    simp [RfcFormIpReading.ipReading, ipAddrOf_eq, asked.hop, asked.bytes, asked.tos]
  have first : ∀ {frames}, Owes (ipMem im) s.host.icmp frames → (∃ why', ev = .configuredOutUnsent f why' ∧ f ∈ frames) ∨
      ∃ call why', ev = .groupOutUnsent call f why' ∧ ReportOf call f :=
    fun owes => sent.imp (fun ⟨_, is, _, queue⟩ => ⟨_, is, owes.unique atSt.inv.owed ▸ queue ▸ .head _⟩)
      fun ⟨call, _, _, is⟩ => ⟨call, _, is⟩
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [.evolved ev] := fun _ inside _ stamped => by
    cases List.mem_singleton.mp inside
    rcases sent with ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> cases stamped
  rcases sent with ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
  · have reached := atSt.goes_quietly (xs := [.down (.request hd.requested), .unsent why]) here counted after run
      ⟨rfl, rfl, .nil, .cons down .nil⟩ (aged.trans (atSt.untimed (latest_singleton_none _ _ rfl))) (atSt.control.after run.runs)
      (atSt.passed.append (by simp)) (loopback := runs_same_loopback run.runs)
    exact ⟨s', _, ran, ⟨_, _, _, _, _, _, reached⟩, by simp [IpEvQuiet, StackAccept.insideOnly], ipOwnClock_at timed,
      atSt.onTime reached timed, fun owes => ⟨f, _, rfl, first owes⟩⟩

/-- The layer below puts off the message offered, and the history says so. -/
theorem IpNativeOffers.puts_off (offers : IpNativeOffers c₀ e4₀ g4 g6 six₀ ctor s l h hd) (now : U64) :
    ∃ s', (ipTakes im).LayerInst.deferred s now = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' l (h ++ [.deferred (callTime now)]) := by
  obtain ⟨_, _, _, _, atSt, here, counted, -⟩ := offers
  obtain ⟨s', ran, after⟩ := here.deferred now
  have reached := atSt.goes_quietly (es := []) (xs := [.deferred (callTime now)]) here counted after .nil ⟨rfl, rfl, .nil, .nil⟩
    (atSt.untimed rfl) (by rw [List.append_nil]; exact atSt.control) (atSt.passed.append (by simp))
  rw [List.append_nil] at reached
  exact ⟨s', ran, _, _, _, _, _, _, reached⟩

#print axioms IpNativeOffers.emits
#print axioms IpNativeOffers.gives_up

end StackGlue.Poll

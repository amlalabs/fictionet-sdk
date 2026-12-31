import FictionetStack.Groups.Stack_holds_source
import IpLayer.Lemmas.Wire
import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollAppliedHeld
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.HoldsNone

/-! # The addresses the host may send from

`Stack::holds_source` asks IP whether it has an address, or takes any with `any_ip` on (`holdsSource_reads`). IP has the
addresses the interface shows, but for the IPv6 ones under test (`ipHas_iff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip (Host.holds4 Host.holds6)
open StackAcceptJoin IpLayerWire
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

/-- IP finds the address among those it has. -/
def IpHas {im : IpMemory} (ip : StackDriven.IpState im) : addresses.Address → Prop
  | .V4 a => Host.holds4 (ipMem im) ip.host (core.num.U32.from_be_bytes a) = ok true
  | .V6 a => Host.holds6 (ipMem im) ip.host (core.num.U128.from_be_bytes a) = ok true

theorem source_held {im : IpMemory} {st : stackOn! lm im} {loc : addresses.Address}
    (holds : udpStackHolds st loc = true) : (UdpLayerRfc.toAddress loc).zero = false ∧ Stack.holds_source lm.mem im.mem st loc = ok true := by
  unfold udpStackHolds at holds
  cases run : Stack.holds_source lm.mem im.mem st loc using Result.cases <;> simp_all

/-- What `Stack::holds_source` answers. -/
theorem holdsSource_reads {im : IpMemory} {st : stackOn! lm im} {a : addresses.Address} {held : Bool}
    (run : Stack.holds_source lm.mem im.mem st a = ok held) :
    if held then st.ip.host.config.any_ip = true ∨ IpHas st.ip a else ¬ IpHas st.ip a := by
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip at run
  obtain ⟨has, found, run⟩ := Library.bind_ok_inv run
  rw [Std.bind_ok] at run
  have has_ : IpHas st.ip a ↔ has = true := by
    cases a <;> simp only [lift, Std.bind_ok] at found <;> simp only [IpHas, found, ok.injEq]
  rw [has_]
  cases has with
  | true => cases Library.ok_inj run; exact .inr rfl
  | false =>
    cases held with
    | false => exact Bool.false_ne_true
    | true =>
      refine .inl ((Bool.eq_false_or_eq_true _).resolve_right fun off => ?_)
      refine Bool.noConfusion (Library.ok_inj (Eq.trans (Eq.symm run) (UdpLayerTop.holds_none
        (lists := ⟨(Array.repeat 4#usize 0#u32).to_slice, (Array.repeat 4#usize 0#u128).to_slice, _⟩) ?_ ?_ ?_ off a)))
      · exact ⟨rfl, rfl, rfl⟩
      · simp [Array.val_to_slice, Array.repeat_val]
      · simp [Array.val_to_slice, Array.repeat_val]

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}

private theorem ipAddrOf_six (a : Std.Array U8 16#usize) : RfcFormIpReading.ipAddrOf (.V6 a) =
    FictionetSpec.Ip.natBytes 16 (core.num.U128.from_be_bytes a).val := (u128_from_be_bytes_wire a).symm

/-- IP's IPv4 addresses are the ones the interface shows. -/
theorem table_four (reached : PublicReached p state m) :
    state.ifaceState.stack.ip.host.v4.val.take state.ifaceState.stack.ip.host.v4_len.val =
      requested4 state.ifaceState.cx.addressing := by
  rw [reached.lower.held.addresses]
  refine Eq.trans ?_ reached.lower.held.addrs4
  simp [liveAddrs4]

/-- IP has the IPv4 addresses the interface shows. -/
theorem ipHas_four (reached : PublicReached p state m) (a : Std.Array U8 4#usize) :
    IpHas state.ifaceState.stack.ip (.V4 a) ↔ HoldsNow state.ifaceState.cx.addressing (.V4 a) := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨table, read, fits, -⟩ := at_.inv.addr4
  obtain ⟨has, run, is⟩ := Library.ok_of_spec (IpLayerHost.holds4_spec (ipMem _) state.ifaceState.stack.ip.host table
    read fits (core.num.U32.from_be_bytes a))
  have shown : table.val.take state.ifaceState.stack.ip.host.v4_len.val = requested4 state.ifaceState.cx.addressing := by
    cases Library.ok_inj read
    exact (congrArg (List.take _) (Slice.from_val ..)).trans (table_four reached)
  simp only [IpHas, run, ok.injEq, is, shown]
  change _ ↔ ∃ c ∈ (requested4 state.ifaceState.cx.addressing).map _, _
  simp [valueOf, UScalar.eq_equiv, -List.map_take]

/-- IP has the IPv6 addresses that the host of the rules holds after the record. -/
theorem ipHas_six (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) {st : IpLayerTop.IpEvolvedState}
    (runs : IpLayerTop.IpNativeRoutedRuns s.ip [] [] [] noSix m.ipLog st) (a : Std.Array U8 16#usize) :
    IpHas state.ifaceState.stack.ip (.V6 a) ↔ (st.hostConfig s.ip).own6 (RfcFormIpReading.ipAddrOf (.V6 a)) = true := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨-, -, -, -, -, -, six⟩ := IpLayerTop.ipNativeRoutedRuns_det (ip ▸ runs) at_.runsInit
  obtain ⟨table, read, fits, is_⟩ := at_.inv.addr6
  obtain ⟨_, has, is⟩ := Library.ok_of_spec (IpLayerHost.holds6_spec (ipMem _) state.ifaceState.stack.ip.host table
    read fits (core.num.U128.from_be_bytes a))
  change table.val.take state.ifaceState.stack.ip.host.v6_len.val = _ at is_
  have each (c : fictionet_layer_ip.Cidr6) :
      (RfcFormIpReading.ipAddrOf (.V6 a) == (IpLayerSend.cidr6Of c).1) = decide (c.address = core.num.U128.from_be_bytes a) := by
    rw [ipAddrOf_six, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun same => UScalar.eq_of_val_eq (natBytes16_inj _ _ (by scalar_tac) (by scalar_tac) same).symm,
      fun same => by rw [← same]; rfl⟩
  have own : (st.hostConfig s.ip).own6 (RfcFormIpReading.ipAddrOf (.V6 a)) =
      st.q.six.held.any fun e => RfcFormIpReading.ipAddrOf (.V6 a) == e.1 := rfl
  simp only [IpHas]
  rw [has, ok.injEq, is, own, six, at_.inv.six.held, List.any_map, is_]
  simp only [Function.comp_def, each]

/-- An IPv6 address IP has is one the interface shows. -/
private theorem ipHas_shown (reached : PublicReached p state m) {a : Std.Array U8 16#usize}
    (has : IpHas state.ifaceState.stack.ip (.V6 a)) : HoldsNow state.ifaceState.cx.addressing (.V6 a) := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached_ip reached
  obtain ⟨table, read, fits, is_⟩ := at_.inv.addr6
  obtain ⟨found, run, is⟩ := Library.ok_of_spec (IpLayerHost.holds6_spec (ipMem _) state.ifaceState.stack.ip.host table
    read fits (core.num.U128.from_be_bytes a))
  obtain rfl := Library.ok_inj (run.symm.trans has)
  change table.val.take state.ifaceState.stack.ip.host.v6_len.val = _ at is_
  rw [is_] at is
  obtain ⟨e, here, same⟩ := List.any_eq_true.mp is.symm
  have named : IpLayerSend.cidr6Of e ∈ st.q.six.held := by rw [at_.inv.six.held]; exact List.mem_map_of_mem here
  rw [at_.inv.six.held_assigned] at named
  obtain ⟨entry, inside, -, cidr⟩ := six_assigned_mem.mp (List.mem_of_mem_take named)
  have inside := List.mem_map_of_mem (f := (·.cidr)) inside
  rw [((reached_ip reached).in_force at_.runsInit).addresses6] at inside
  change entry.cidr ∈ ipConfiguredCidrs6 state.ifaceState.stack.ip at inside
  rw [reached.lower.held.configured6, cidr] at inside
  obtain ⟨c, asked, same'⟩ := List.mem_map.mp inside
  rw [reached.lower.held.addresses]
  exact ⟨_, List.mem_map_of_mem asked, (natBytes16_inj _ _ (by scalar_tac) (by scalar_tac)
    (congrArg Prod.fst same')).trans (congrArg (·.val) (of_decide_eq_true same))⟩

/-- An address IP has is one the interface shows. -/
theorem holdsNow_of_ipHas (reached : PublicReached p state m) {a : addresses.Address}
    (has : IpHas state.ifaceState.stack.ip a) : HoldsNow state.ifaceState.cx.addressing a := by
  cases a with
  | V4 a => exact (ipHas_four reached a).mp has
  | V6 a => exact ipHas_shown reached has

/-- **IP has the addresses the interface shows**, but for an IPv6 one that is under test. -/
theorem ipHas_iff (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (a : addresses.Address) : IpHas state.ifaceState.stack.ip a ↔
      HoldsNow state.ifaceState.cx.addressing a ∧ ¬ Tentative s r state.ifaceState.cx.addressing a := by
  cases a with
  | V4 a => rw [ipHas_four reached]; exact ⟨fun has => ⟨has, nofun⟩, And.left⟩
  | V6 a =>
    have reads (st) : (if (RfcFormIpReading.ipAddrOf (.V6 a)).length = 16 then
        (IpLayerTop.IpEvolvedState.hostConfig s.ip st).own6 (RfcFormIpReading.ipAddrOf (.V6 a))
        else (st.hostConfig s.ip).local4 (RfcFormIpReading.ipAddrOf (.V6 a))) =
          (st.hostConfig s.ip).own6 (RfcFormIpReading.ipAddrOf (.V6 a)) :=
      ite_eq_left (by simp [RfcFormIpReading.ipAddrOf, RfcFormIpReading.ipWire])
    refine ⟨fun has => ⟨ipHas_shown reached has, fun ⟨_, _, st, run, none_⟩ => ?_⟩, fun ⟨here, held⟩ => ?_⟩
    · exact Bool.false_ne_true ((none_.symm.trans (reads st)).trans ((ipHas_six reached holds.ip (log ▸ IpLayerTop.runs_any_start run.runs) a).mp has))
    · by_contra no
      obtain ⟨st, run⟩ := reached.controlled
      have run := holds.control run.control
      refine held ⟨rfl, here, st, log ▸ run, ?_⟩
      exact (reads st).trans <| Bool.eq_false_iff.mpr fun own => no ((ipHas_six reached holds.ip (IpLayerTop.runs_any_start run.runs) a).mpr own)

/-- An IPv6 address of the host in one run of IP's record is shown by the interface, and is not under test. -/
theorem own6_now (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    {a : Std.Array U8 16#usize}
    (own : IpNow s r fun st => (st.hostConfig s.ip).own6 (RfcFormIpReading.ipAddrOf (.V6 a)) = true) :
    HoldsNow state.ifaceState.cx.addressing (.V6 a) ∧ ¬ Tentative s r state.ifaceState.cx.addressing (.V6 a) := by
  obtain ⟨_, run, own⟩ := own
  exact (ipHas_iff reached holds log _).mp ((ipHas_six reached holds.ip (log ▸ IpLayerTop.runs_any_start run.runs) a).mpr own)

#print axioms holdsSource_reads
#print axioms ipHas_iff

end StackAccept

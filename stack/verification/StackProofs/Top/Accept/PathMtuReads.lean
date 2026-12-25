import FictionetStack.Groups.Stack_path_mtu
import IpLayer.Lemmas.Pmtu
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollNativeRoutedLiftOps

/-! # The path MTU that the stack answers

`Stack::path_mtu` answers what IP's record says the path takes (`pathTakes`): of an IPv4 destination the estimate of
RFC 1191, of an IPv6 one that of RFC 8201, and never more than the interface sends (`pathMtu_reads`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire
open StackEffect.Tx (ipMem)
open StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The octets of the longest packet that goes whole from `from_` to `to_`, at the state `st` of IP's rules. -/
def pathTakes (c : fictionet_layer_ip.Config) (st : IpLayerTop.IpEvolvedState) (from_ to_ : addresses.Address) : Nat :=
  let host := st.q.cfg6 (st.hostConfig c)
  let path : PathKey := ⟨isV6 to_, RfcFormIpReading.ipAddrOf from_, RfcFormIpReading.ipAddrOf to_, 0⟩
  let limit := st.q.paths.sendLimit host path
  if isV6 to_ then min host.mtu6 limit else st.q.pmtu4.limit limit (addr4 path.destination)

private theorem header4 : (UScalar.cast .U32 fictionet_layer_ip.v4.HEADER).val = 20 := by
  rw [IpEffect.v4_HEADER_eq, UScalar.cast_val_eq]; rfl

private theorem header6 : (UScalar.cast .U32 fictionet_layer_ip.v6.HEADER).val = 40 := by
  rw [IpEffect.v6_HEADER_eq, UScalar.cast_val_eq]; rfl

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings}

/-- `Stack::path_mtu` answers what the path takes, up to the longest IPv6 packet without a jumbo option. Of an IPv6 path
that is no less than every IPv6 link must take (RFC 8200 5), if the interface takes as much. -/
theorem pathMtu_reads (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (to_ : addresses.Address) :
    ∃ st mtu, Machines.Rfc.Runs (ipStart s) (IpLayerTop.IpNativeRoutedStep s.ip) m.ipLog st ∧
      Stack.path_mtu state.ifaceState.stack to_ = ok mtu ∧ (∀ from_, mtu.val = min 65575 (pathTakes s.ip st from_ to_)) ∧
      (isV6 to_ = true → min state.ifaceState.stack.ip.host.config.mtu.val 1280 ≤ mtu.val) := by
  obtain ⟨c, _, _, _, _, st, at_⟩ := reached_ip reached
  have run_ : ControlRun s.ip (ipStart s) m.ipLog st := by
    unfold ipStart; rw [ip]; exact (at_.control reached.covered).control.any_start
  have inv := at_.inv.toRoutedInv
  have config := at_.hostConfig_eq
  rw [← ip] at config
  have most := inv.cfgOk.mtu_le
  have least := (nativeConfigOk_mtu4_ge_68 inv.cfgOk).1
  have sum4 := header4
  have sum6 := header6
  unfold Stack.path_mtu
  cases to_ with
  | V4 a =>
    obtain ⟨entries, view, learned, floor, -⟩ := inv.pmtu4
    obtain ⟨payload, read, value⟩ := IpLayerPmtu.payload_max4_native _ _ entries view (core.num.U32.from_be_bytes a)
    have limit := IpLayerPmtu.ipv4CacheAt_limit entries state.ifaceState.stack.ip.host.path_mtu_entries.1.val
      c.mtu.val state.ifaceState.stack.ip.host.now
      state.ifaceState.stack.ip.host.config.path_mtu_expiry_ms.1 (core.num.U32.from_be_bytes a)
    rw [IpLayerPmtu.ipv4CacheAt, ← at_.aged, ← learned, IpLayerPmtu.limit_estimates4] at limit
    have takes : payload.val + 20 = st.q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes a).bv := by
      have low := IpLayerPmtu.pathSlot4_floor entries state.ifaceState.stack.ip.host.path_mtu_entries.1.val
        (core.num.U32.from_be_bytes a) fun row here some_ => (floor row here some_).1
      rw [limit, value, inv.pmax.payload4]
      split
      · rename_i held
        have := low held.1
        omega
      · omega
    have small := inv.pmax.payload4
    have less := IpLayerPmtu.payload_max4_le read
    obtain ⟨mtu, added, is_⟩ := Library.ok_of_spec (U32.add_spec (x := payload)
      (y := UScalar.cast .U32 fictionet_layer_ip.v4.HEADER) (by scalar_tac))
    refine ⟨st, mtu, controlRun_runs run_, ?_, fun from_ => ?_, ?_⟩
    · simp only [lift, Std.bind_ok]
      erw [read, Std.bind_ok]
      exact added
    · unfold pathTakes
      rw [config]
      change _ = min 65575 (st.q.pmtu4.limit (HostPaths.sendLimit _ _ _) (addr4 (wire _)))
      rw [show HostPaths.sendLimit _ _ _ = c.mtu.val from rfl]
      rw [is_, sum4, takes, ← u32_from_be_bytes_wire, addr4_natBytes]
      omega
    · exact nofun
  | V6 a =>
    have reads := inv.payload_max6_at _ (fun _ => at_.aged) (core.num.U128.from_be_bytes a)
    obtain ⟨payload, read, value⟩ := reads [] 0
    obtain ⟨mtu, added, is_⟩ := Library.ok_of_spec (U32.add_spec (x := payload)
      (y := UScalar.cast .U32 fictionet_layer_ip.v6.HEADER) (by scalar_tac))
    refine ⟨st, mtu, controlRun_runs run_, ?_, fun from_ => ?_, ?_⟩
    · simp only [lift, Std.bind_ok]
      erw [read, Std.bind_ok]
      exact added
    · obtain ⟨_, again, value⟩ := reads (RfcFormIpReading.ipAddrOf from_) 0
      cases Library.ok_inj (read.symm.trans again)
      unfold pathTakes
      rw [config, is_, sum6, value, u128_from_be_bytes_wire]
      rfl
    · intro _
      obtain ⟨entries, _, _, records, bounds⟩ := inv.pmtu
      have floor := inv.pmax.mtu6_floor
      have estimate := (IpLayerPmtu.estimate_bounds_effective _ floor inv.pmax.mtu6_le
        (records ▸ IpLayerPmtu.shape_of_table (IpLayerPathReport.tableOk_held6 bounds)) 
        (k := ⟨true, [], FictionetSpec.Ip.natBytes 16 (core.num.U128.from_be_bytes a).val, 0⟩) rfl).1
      rw [is_, sum6, value, inv.cfgEq]
      change _ ≤ min 65575 (min _ (HostPaths.estimate _ _ _))
      omega

#print axioms pathMtu_reads

end StackAccept

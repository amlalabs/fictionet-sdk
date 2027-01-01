import IpLayer.Top.Inside.Receives
import IpLayer.Top.Settings.CallsAt

/-! # The sizes that a transport asks IP for (RFC 9293 3.7.1: MMS_R and MMS_S) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerPmtu IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **`Ip::max_sizes4`** answers the sizes that the rules name for the path, and IP stays as it is. -/
theorem CallsAt.max_sizes4 (here : CallsAt mem c₀ limits h k s st) (now : U64) (query : U32 × U32 × U8) :
    ∃ sizes, Ip.max_sizes4 mem s now query = ok sizes ∧
      IpNativeRoutedStep c₀ st (.evolved (.normal (.maxSizes
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ sizes.1.val sizes.2.val))) st := by
  have inv := here.at_.inv
  obtain ⟨entries, learned, cache, floor, -⟩ := inv.pmtu4
  obtain ⟨sizes, run, -, send⟩ := max_sizes4_native mem s now query _ learned
  obtain ⟨_, again, receive⟩ := inv.max_sizes4_receives now query
  cases Library.ok_inj (run.symm.trans again)
  have link : 68 ≤ h.config.mtu.val := le_trans (by split <;> decide) inv.cfgOk.mtu_ge
  rw [inv.cfgEq] at floor
  have rule : Whole.MaxSizesWithPmtu4 { h.host with emtu4 := Whole.emtu4Of h.host st.q.reassembly_data4 } st.q.paths
      (estimates4 st.q.pmtu4) ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ sizes.1.val sizes.2.val := by
    rw [cache, here.aged, ← ipv4CacheAt_eq_N]
    refine ⟨rfl, receive, ?_⟩
    show sizes.2.val + 20 = (ipv4CacheAt entries _ _ _).limit _ (addr4 (natBytes 4 query.2.1.val))
    rw [addr4_natBytes, ipv4CacheAt_limit, send, inv.pmax.payload4, inv.cfgEq]
    show _ = if _ then min h.config.mtu.val _ else h.config.mtu.val
    split_ifs with learnt
    · have := pathSlot4_floor entries _ _ (fun row inside some_ => (floor row inside some_).1) learnt.1
      exact (Nat.add_min_add_right ..).symm.trans (congrArg₂ min (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel (by omega)))
    · omega
  refine ⟨sizes, run, IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) ⟨?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  rw [show (st.hosts c₀).now st.q = h.host from here.at_.host]
  exact rule

end IpLayerTop

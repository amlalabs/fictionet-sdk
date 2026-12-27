import StackProofs.Top.Glue.PollUdpRetainedBundleArrive
import StackProofs.Top.Glue.PollUdpRetainedBundleNew
import StackProofs.Top.Glue.PollUdpRetainedBundleSend
import StackProofs.Top.Glue.PollUdpRetainedBundleV6
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollUdpRetainedBundleProgress

/-! The complete retained UDP layer and its native constructor. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedBundlePack

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Reading UDP's `TooBig` lesson is quiet on `RetainedUdpBundleRel`. -/
theorem retainedUdp_learns_quiet
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h, RetainedUdpBundleRel mem c₀ facts₀ n s l h →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet (StackHeadlineJoin.udpTakes mem) (UdpLayerTop.udpLearns mem)
      (fun s h => ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n s l h) valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned _ := rfl
  keeps := fun ⟨l, rel⟩ => ⟨l, rel.clear_too_big⟩
  valid_of := fun ⟨l, rel⟩ read => good _ l _ rel _ read
  held _ := rfl
  held_refused _ _ := rfl
  release := by
    intro s now k r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩
  refused := by
    intro s now why r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩

/-- UDP pads nothing behind it on `RetainedUdpBundleRel`. -/
theorem retainedUdp_pads_nothing
    (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    PadsNothing (StackHeadlineJoin.udpTakes mem)
      (fun s => ∃ l h, RetainedUdpBundleRel mem c₀ facts₀ n s l h) :=
  UdpLayerTop.pads_nothing mem _

/-- Raw whole-layer `MeetsRfc` assembly for `retainedUdpForm` and
`RetainedUdpBundleRel` under ordinary `udpApiWithPull` call admission
(`admits := fun _ _ => True`). -/
theorem retainedUdp_meets_rfc_raw
    {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (lf : LayerFactsOf c₀ facts₀) :
    MeetsRfc (StackHeadlineJoin.udpTakes mem)
      (udpApiWithPull mem (StackDriven.udpApi mem))
      (retainedUdpForm facts₀ c₀) udpPullReading Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
      (RetainedUdpBundleRel mem c₀ facts₀ n)
      (fun _ _ => True) (fun _ _ => True) false (some Udp.Host.udpArrivalEvidence) where
  kept := fun rel => rel.kept
  arrive := fun now b rel =>
    retainedUdpBundleRel_arrive (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) (udpRowsOkOfLawful storage.rows) lf now b rel
  call := fun now q adm rel => retainedUdpBundleRel_call storage lf now q adm rel
  pull := fun now rel =>
    retainedUdpBundleRel_pull (UdpLayerRfc.Lawful.of_chain storage.metas)
      (udpRowsOkOfLawful storage.rows) lf.send_facts now rel
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := fun now rel => retainedUdpBundleRel_prepare storage.metas storage.rows lf.send_facts now rel
  unblocked := fun rel => retainedUdpBundleRel_unblocked storage.rows rel
  wake := fun rel => retainedUdpBundleRel_wake storage.rows lf.send_facts rel
  progress := retainedUdpBundleRel_progress storage.metas storage.rows lf.send_facts

/-- Strengthened whole-layer `MeetsRfc` matching `ParametricJoinedBundle.m₄`
and `UdpBundlePack.m₄` verbatim (`sizedDown := fun rq len => len = rq.payload.val`). -/
theorem retainedUdp_meets_rfc
    {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (lf : LayerFactsOf c₀ facts₀) :
    MeetsRfc (StackHeadlineJoin.udpTakes mem)
      (udpApiWithPull mem (StackDriven.udpApi mem))
      (retainedUdpForm facts₀ c₀) udpPullReading Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
      (RetainedUdpBundleRel mem c₀ facts₀ n)
      (fun _ _ => True) (fun rq len => len = rq.payload.val) false (some Udp.Host.udpArrivalEvidence) :=
  StackHeadlineJoin.meetsRfc_strengthen_sizedDown_noUnit
    (retainedUdp_meets_rfc_raw storage lf)
    StackHeadlineJoin.udpReading_down_len

/-- Complete active retained `UdpBundlePack` constructed directly from
`Udp.new`, supplying `r₄ = retainedUdpForm facts₀ c₀`,
`Rel₄ = RetainedUdpBundleRel mem c₀ facts₀ n`, `start₄`, `m₄`, `keepsTooBig`,
`failedV6`, and `waitingV6`. -/
theorem retainedUdpBundlePack_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (storage : UdpStorageLaws mem)
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts)
      (pack : UdpBundlePack mem s₀ RetainedUdpEvent),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsPk mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      c₀.slotCount = Udp.Host.udpSlotCount (uRowsPk mem) arenas.rows ∧
      pack.r₄ = retainedUdpForm facts₀ c₀ ∧
      pack.Rel₄ = RetainedUdpBundleRel mem c₀ facts₀ n := by
  intro v4 v6 s4
  obtain ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, hStart⟩ :=
    retainedUdpBundleRel_of_new mem storage.rows config host arenas s₀ start
  let pack : UdpBundlePack mem s₀ RetainedUdpEvent :=
    { r₄ := retainedUdpForm facts₀ c₀
      Rel₄ := RetainedUdpBundleRel mem c₀ facts₀ n
      start₄ := hStart
      m₄ := retainedUdp_meets_rfc storage hLf
      keepsTooBig := fun rel => rel.clear_too_big
      failedV6 := fun now token related => retainedUdpBundleRel_failed_v6 storage.rows now token related
      waitingV6 := fun token before prep ipv6 related =>
        retainedUdpBundleRel_waiting_v6 storage.metas storage.rows token before prep ipv6 related }
  exact ⟨c₀, n, facts₀, pack, hF, hLf, hFb, hSlots, rfl, rfl⟩

end RetainedBundlePack

#print axioms retainedUdp_learns_quiet
#print axioms retainedUdp_pads_nothing
#print axioms retainedUdp_meets_rfc_raw
#print axioms retainedUdp_meets_rfc
#print axioms retainedUdpBundlePack_of_new

end StackGlue.Poll

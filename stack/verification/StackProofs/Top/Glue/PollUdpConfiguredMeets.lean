import StackProofs.Top.Glue.PollUdpConfiguredProgress
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Lemmas.UdpJoin
import StackProofs.Top.Driven.Rel
import UdpLayer.Top.CallForm
import UdpLayer.Top.Join.Learned
import UdpLayer.Step.New
import RfcFormTcpReading

/-! Whole-layer `MeetsRfc` packaging for the evolving-configuration UDP
layer (`udpConfiguredForm` / `UdpConfiguredStableRel`), feeding
`ParametricJoinedBundle.m₄` and `UdpBundlePack` with ordinary
`udpApiWithPull` call admission (`admits := fun _ _ => True`), strengthened
`sizedDown := fun rq len => len = rq.payload.val`, `LearnsQuiet`,
`PadsNothing`, `failed_v6`, `waiting_for_v6`, and `Udp.new` start. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredMeetsPackaging

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMt (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Arrival clause type of `MeetsRfc` for `UdpConfiguredStableRel`. -/
abbrev UdpConfiguredArriveClause (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop :=
  ∀ {s l h} (now : U64) (b : Bl),
    UdpConfiguredStableRel mem c₀ facts₀ n s l h →
    withArrivalEvidence (some Udp.Host.udpArrivalEvidence) b
      (∃ a s', (StackHeadlineJoin.udpTakes mem).arrive s now b = ok (a, s') ∧
        Hands TcpProtoSpec.HostCalls.tcpBack b a ∧
        ((∃ es, (a ≠ .Held → UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ .below b :: answer a)) ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
          OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
            ((udpConfiguredForm facts₀ c₀).clock l now) ∧
          (a = .Held → HeldThen (StackHeadlineJoin.udpTakes mem) (udpConfiguredForm facts₀ c₀)
            (fun _ _ => True) (UdpConfiguredStableRel mem c₀ facts₀ n) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why, True →
            ∃ s'' es', (StackHeadlineJoin.udpTakes mem).refused s' now why = ok s'' ∧
              UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es')
                (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
              (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
              OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
                ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
                ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)) ∨
         (a = .Done ∧
          (OwesPrepare (StackHeadlineJoin.udpTakes mem) s now ∨
            HeldBack (StackHeadlineJoin.udpTakes mem) s now) ∧
          (udpConfiguredForm facts₀ c₀).controlOnly l (udpPullReading.below (downs h) (.record b)) ∧
          ∃ es, UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.offered b]) ∧
            (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
            OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
              ((udpConfiguredForm facts₀ c₀).clock l now))))

/-- Addressed API call clause type of `MeetsRfc` for `UdpConfiguredStableRel`
under `udpApiWithPull` with ordinary admission. -/
abbrev UdpConfiguredCallClause (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop :=
  ∀ {s l h} (now : U64) (q : UdpPullCall),
    (udpApiWithPull mem (StackDriven.udpApi mem)).admits s q →
    UdpConfiguredStableRel mem c₀ facts₀ n s l h →
    ∃ x s' es, (udpApiWithPull mem (StackDriven.udpApi mem)).call s now q = ok (x, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
      (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
      OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
        ((udpConfiguredForm facts₀ c₀).clock l now)

/-- Raw report-pull clause type of `MeetsRfc` for `UdpConfiguredStableRel`. -/
abbrev UdpConfiguredPullClause (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) : Prop :=
  ∀ {s l h} (now : U64),
    UdpConfiguredStableRel mem c₀ facts₀ n s l h →
    ∃ p s' es, (StackHeadlineJoin.udpTakes mem).pull s now = ok (p, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ pulled p) ∧
      (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
      OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
        ((udpConfiguredForm facts₀ c₀).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True →
        ∃ s'' es', (StackHeadlineJoin.udpTakes mem).refused s' now why = ok s'' ∧
          UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)

/-- Constructor bridge: any state built by `Udp.new` starts in
`UdpConfiguredStableRel` at empty log and boundary history, exposing the
exact initial configuration `c₀`, row count `n`, `facts₀ = udpLayerFacts ...`,
`LayerFactsOf c₀ facts₀`, and `FactsMatchesBase facts₀ c₀`. -/
theorem udpConfiguredStableRel_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsLawful (uRowsMt mem))
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsMt mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      c₀.slotCount = Udp.Host.udpSlotCount (uRowsMt mem) arenas.rows ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s₀ [] [] := by
  have captured := new_configures_bootstrap mem config host arenas s₀ start
  set b := s₀.bootstrap.mode
  have hb : mem.BOOTSTRAP = ok b := captured
  intro v4 v6 s4
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨n, hcfg, hsim0, hreads, cleared⟩ := new_sim mem rows config host arenas s₀ hb start
  set ad : UdpEffect.AddressLists :=
    { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32),
      v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128),
      any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false }
  have hv4eq : v4 = ad.v4.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) [] = _
    rw [hreads.ipv4]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v4 : Result _) = pure ad.v4 from rfl, map_pure]; rfl)
  have hv6eq : v6 = ad.v6.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) [] = _
    rw [hreads.ipv6]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v6 : Result _) = pure ad.v6 from rfl, map_pure]; rfl)
  rw [hv4eq, hv6eq]
  set c₀ : Cfg :=
    { s4 := s4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
      cap := config.payload_bytes.val, ephemeralKey := host.ephemeral_key,
      slotCount := Udp.Host.udpSlotCount (uRowsMt mem) arenas.rows,
      addrs := ad, boot := b }
  set facts₀ : Udp.Host.Facts :=
    Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max config.payload_bytes host.ephemeral_key
      (Udp.Host.udpSlotCount (uRowsMt mem) arenas.rows) ephemeral_draw
  have hlf : LayerFactsOf c₀ facts₀ :=
    udpLayerFacts_eq (uRowsMt mem) config host arenas s4 ad b (new_any_ip_off mem config host arenas s₀ start)
  have hcoh : facts₀.Coherent :=
    factsCoherent_of_cfg hcfg facts₀ hlf.settings hlf.send_buffer hlf.max_send_options
      hlf.host_addresses hlf.send_tunnel_ports hlf.local_fragmentation hlf.send_facts hlf.host
      (by rw [hlf.ephemeral]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [hlf.ephemeral, hlf.ephemeral_draw]; exact ephemeralDrawOf_valid c₀.ephemeralKey k ports req)
  have rcr0 := ResolutionCallRel.initial mem hcoh hsim0 cleared
  have run0 : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) []
      { res := { udp := { host := { ports := [] } } }, live := none } :=
    .nil ⟨hcoh, rfl⟩
  have kept0 : Kept (udpConfiguredForm facts₀ c₀) udpPullReading [] [] :=
    ⟨⟨_, run0⟩, rfl, rfl, .nil, .nil⟩
  refine ⟨c₀, n, facts₀, rfl, hlf, factsMatchesBase_of_layerFactsOf hlf, rfl,
    { res := { udp := { host := { ports := [] } } }, live := none }, [],
    ⟨run0, kept0, rcr0.sim.config.send_error,
      ⟨rcr0.sim, rcr0.agrees, rcr0.queueMap, rcr0.heads, rcr0.fifo,
        rcr0.tailsReady, rcr0.tagPresent, rcr0.emptyReady⟩,
      fun _ _ hmem => by cases hmem⟩⟩

/-- Reading UDP's `TooBig` lesson is quiet on `UdpConfiguredStableRel`. -/
theorem udpConfigured_learns_quiet
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h, UdpConfiguredStableRel mem c₀ facts₀ n s l h →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet (StackHeadlineJoin.udpTakes mem) (UdpLayerTop.udpLearns mem)
      (fun s h => ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) valid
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

/-- UDP pads nothing behind it on `UdpConfiguredStableRel`. -/
theorem udpConfigured_pads_nothing
    (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    PadsNothing (StackHeadlineJoin.udpTakes mem)
      (fun s => ∃ l h, UdpConfiguredStableRel mem c₀ facts₀ n s l h) :=
  UdpLayerTop.pads_nothing mem _

/-- Raw whole-layer `MeetsRfc` assembly for `udpConfiguredForm` and
`UdpConfiguredStableRel`, combining arrival, ordinary call, and report-pull
clauses with native `header`, `want`, `prepare`, `unblocked`, `wake`, and
`progress` proofs under ordinary `udpApiWithPull` call admission. -/
theorem udpConfigured_meets_rfc_raw_of_calls
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsMt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hArrive : UdpConfiguredArriveClause mem c₀ facts₀ n)
    (hCall : UdpConfiguredCallClause mem c₀ facts₀ n)
    (hPull : UdpConfiguredPullClause mem c₀ facts₀ n) :
    MeetsRfc (StackHeadlineJoin.udpTakes mem)
      (udpApiWithPull mem (StackDriven.udpApi mem))
      (udpConfiguredForm facts₀ c₀) udpPullReading Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
      (UdpConfiguredStableRel mem c₀ facts₀ n)
      (fun _ _ => True) (fun _ _ => True) false (some Udp.Host.udpArrivalEvidence) where
  kept := fun rel => rel.kept
  arrive := hArrive
  call := hCall
  pull := hPull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := fun now rel => udpConfiguredStableRel_prepare hM hRows hSendFacts now rel
  unblocked := fun rel => udpConfiguredStableRel_unblocked hRows rel
  wake := fun rel => udpConfiguredStableRel_wake hRows hSendFacts rel
  progress := udpConfiguredStableRel_progress hM hRows hSendFacts

/-- Strengthened whole-layer `MeetsRfc` matching `ParametricJoinedBundle.m₄`
and `UdpBundlePack.m₄` verbatim (`sizedDown := fun rq len => len = rq.payload.val`). -/
theorem udpConfigured_meets_rfc_of_calls
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsMt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hArrive : UdpConfiguredArriveClause mem c₀ facts₀ n)
    (hCall : UdpConfiguredCallClause mem c₀ facts₀ n)
    (hPull : UdpConfiguredPullClause mem c₀ facts₀ n) :
    MeetsRfc (StackHeadlineJoin.udpTakes mem)
      (udpApiWithPull mem (StackDriven.udpApi mem))
      (udpConfiguredForm facts₀ c₀) udpPullReading Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
      (UdpConfiguredStableRel mem c₀ facts₀ n)
      (fun _ _ => True) (fun rq len => len = rq.payload.val) false (some Udp.Host.udpArrivalEvidence) :=
  StackHeadlineJoin.meetsRfc_strengthen_sizedDown_noUnit
    (udpConfigured_meets_rfc_raw_of_calls hM hRows hSendFacts hArrive hCall hPull)
    StackHeadlineJoin.udpReading_down_len

/-- Complete evolving-UDP bundle witness from `Udp.new`, supplying every field
required by `ParametricJoinedBundle.m₄` and `UdpBundlePack` (`start₄`, `m₄`,
`keepsTooBig`, `failedV6`, `waitingV6`, `PadsNothing`, `LearnsQuiet`). -/
theorem udpConfigured_bundle_witness_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsMt mem))
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀))
    (hCalls : ∀ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts), LayerFactsOf c₀ facts₀ →
      UdpConfiguredArriveClause mem c₀ facts₀ n ∧
      UdpConfiguredCallClause mem c₀ facts₀ n ∧
      UdpConfiguredPullClause mem c₀ facts₀ n) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsMt mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s₀ [] [] ∧
      MeetsRfc (StackHeadlineJoin.udpTakes mem)
        (udpApiWithPull mem (StackDriven.udpApi mem))
        (udpConfiguredForm facts₀ c₀) udpPullReading Udp.maxLength
        TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
        (UdpConfiguredStableRel mem c₀ facts₀ n)
        (fun _ _ => True) (fun rq len => len = rq.payload.val) false (some Udp.Host.udpArrivalEvidence) ∧
      (∀ {u l h}, UdpConfiguredStableRel mem c₀ facts₀ n u l h →
        UdpConfiguredStableRel mem c₀ facts₀ n { u with too_big := none } l h) ∧
      (∀ {u h} (now token : U64), (∃ l, UdpConfiguredStableRel mem c₀ facts₀ n u l h) →
        ∃ u', (StackHeadlineJoin.udpTakes mem).LayerInst.failed_v6 u now token = ok u' ∧
          ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n u' l (h ++ [.failed token.val])) ∧
      (∀ {u₀ u h₀ h now hd} (token : U64),
        (∃ l, UdpConfiguredStableRel mem c₀ facts₀ n u₀ l h₀) →
        (StackHeadlineJoin.udpTakes mem).LayerInst.prepare u₀ now = ok (some hd, u) →
        (∃ a, hd.requested.destination = .V6 a) →
        (∃ l, UdpConfiguredStableRel mem c₀ facts₀ n u l h) →
        ∃ w d, (StackHeadlineJoin.udpTakes mem).LayerInst.waiting_for_v6 u token = ok w ∧
          (StackHeadlineJoin.udpTakes mem).LayerInst.deferred w now = ok d ∧
          ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n d l (h ++ [.waiting token.val, .deferred (callTime now)])) ∧
      PadsNothing (StackHeadlineJoin.udpTakes mem)
        (fun s => ∃ l h, UdpConfiguredStableRel mem c₀ facts₀ n s l h) ∧
      LearnsQuiet (StackHeadlineJoin.udpTakes mem) (UdpLayerTop.udpLearns mem)
        (fun s h => ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) (fun _ => True)
        (fun s => s.too_big) (fun s => { s with too_big := none }) := by
  intro v4 v6 s4
  obtain ⟨c₀, n, facts₀, hEq, hlf, hBase, _, start₄⟩ :=
    udpConfiguredStableRel_of_new mem hRows config host arenas s₀ start
  obtain ⟨hArrive, hCall, hPull⟩ := hCalls c₀ n facts₀ hlf
  exact ⟨c₀, n, facts₀, hEq, hlf, hBase, start₄,
    udpConfigured_meets_rfc_of_calls hM hRows hlf.send_facts hArrive hCall hPull,
    fun rel => rel.clear_too_big,
    fun now token rel => udpConfiguredStableRel_failed_v6 hRows now token rel,
    fun token bef prep v6 rel => udpConfiguredStableRel_waiting_v6 hM hRows token bef prep v6 rel,
    udpConfigured_pads_nothing mem c₀ facts₀ n,
    udpConfigured_learns_quiet (fun _ _ _ _ _ _ => trivial)⟩

end ConfiguredMeetsPackaging

#print axioms udpConfiguredStableRel_of_new
#print axioms udpConfigured_learns_quiet
#print axioms udpConfigured_pads_nothing
#print axioms udpConfigured_meets_rfc_raw_of_calls
#print axioms udpConfigured_meets_rfc_of_calls
#print axioms udpConfigured_bundle_witness_of_new

end StackGlue.Poll

import RfcFormTcpInPlace
import FictionetStack
import NetProofs.Lemmas.Facade
import NetProofs.Lemmas.InstallRoutes
import StackForm
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.Reasm6Delivers
import UdpLayer.Top.CallForm
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal

/-! # Core bridges & parameterized stack proofs for `fictionet-net` (`NetTopCore`)

Proves every constructor decomposition, storage law, seam lemma, `sizedDown`
upgrade, `StackOnTime` combinator, and four-layer `StackMeetsRfc` /
`StackOnTime` join needed by `NetTop` (`net_meets_rfc`, `net_on_time`,
`net_meets_rfc_open`, `net_on_time_open`), parameterized only on the link
layer's `MeetsRfc` producer (`LinkMeetsRfcProducer`, matching
`LinkLayerNdBridge.link_meets_rfc` definitionally):

1. **Seed-to-key bridge (`key_of_seed_spec`)**: `fictionet_stack.key_of_seed`
   never panics for any `u64` seed and places `seed.to_le_bytes()` in bytes
   `0..8` of the 32-byte RFC 6528 TCP secret key, zero-filling bytes `8..32`.
2. **`Stack.new` constructor decomposition (`stack_new_parts`)**: any state
   `st` accepted by `Stack.new medium address mtu seed 0` (with RFC-valid MTU
   `ipv4MinReassembly ≤ mtu ≤ MESSAGE_MAX`) has `st.link` equal to the exact
   output of `Link.new` on `LinkConfig.DEFAULT` and `st.ip` equal to the exact
   output of `Ip.build` on `Config.new mtu` with empty initial address/group
   slices.
3. **Seam compatibility (`ipBackUp_eq_pairBack`, `meetsRfc_sizedDown_of_down`)**:
   proves `RfcFormIpReading.ipBackUp = pairBack Udp.Host.udpBack`,
   `TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack`, and upgrades any
   `NoUnit`-above transport `MeetsRfc` whose `Reading.down` records
   `rq.payload.val = octets.length` (`udpReading`, `tcpReading`, `tcpReadingN`)
   to `sizedDown := fun rd n => n = rd.payload.val` with zero layer-crate edits.
4. **Whole-stack safety & timeliness (`net_meets_rfc_of_link`,
   `net_on_time_of_link`, `net_meets_rfc_open_of_link`,
   `net_on_time_open_of_link`)**: proves `StackMeetsRfc` and `StackOnTime` over
   the four-layer stack assembled from `Stack.new`, TCP, and UDP. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace NetTopCore

/-! ## Basic monadic and list helpers -/

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private abbrev bind_eq_ok_elim := @TcpLayerArrive.bind_ok_inv

private theorem forall2_snoc_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {x : α} {ys : List β},
      List.Forall₂ R (xs ++ [x]) ys → ∃ y, R x y
  | [], x, _, h => by
    cases h with
    | cons hxy _ => exact ⟨_, hxy⟩
  | _ :: xs, x, _, h => by
    cases h with
    | cons _ htail => exact forall2_snoc_left htail

/-! ## 1. `key_of_seed` totality and RFC 6528 key layout -/

private theorem array_update_ok {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    Std.Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by simp [a.property, hi]
  simp [Std.Array.update, List.getElem?_eq_getElem hl, Std.Array.set]

private theorem key_of_seed_loop_spec :
    ∀ (rem : Nat) (key : Std.Array U8 32#usize) (octets : Std.Array U8 8#usize) (idx : Usize),
      idx.val + rem = 8 →
      ∃ out, key_of_seed_loop key octets idx = ok out ∧
        (∀ j, j < idx.val → out.val[j]? = key.val[j]?) ∧
        (∀ j, idx.val ≤ j → j < 8 → out.val[j]? = octets.val[j]?) ∧
        (∀ j, 8 ≤ j → out.val[j]? = key.val[j]?)
  | 0, key, octets, idx, hsum => by
    have hge : ¬ (idx < 8#usize) := by
      intro hlt; have : idx.val < 8 := hlt; omega
    refine ⟨key, ?_, (fun _ _ => rfl), (fun j h1 h2 => by omega), (fun _ _ => rfl)⟩
    rw [key_of_seed_loop]
    simp [hge]
  | rem + 1, key, octets, idx, hsum => by
    have hlt8 : idx.val < 8 := by omega
    have hlt_u : idx < 8#usize := hlt8
    have hlt32 : idx.val < (32#usize : Usize).val := by change idx.val < 32; omega
    have hlt8' : idx.val < (8#usize : Usize).val := hlt8
    obtain ⟨b, hb, hbv⟩ := ok_of_spec
      (Std.Array.index_usize_spec octets idx (by simp [octets.property]; exact hlt8))
    have hupd := array_update_ok key idx b hlt32
    obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
      (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have hidx1_eq : idx1.val = idx.val + 1 := by
      have h1 : (1#usize : Usize).val = 1 := rfl
      omega
    obtain ⟨out, hout, hpre, hmid, hpost⟩ :=
      key_of_seed_loop_spec rem (key.set idx b) octets idx1 (by omega)
    have hset_val : (key.set idx b).val = key.val.set idx.val b := by
      simp [Std.Array.set]
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · rw [key_of_seed_loop]
      simp only [hlt_u, ↓reduceIte, hb, hupd, hidx1, Std.bind_tc_ok, Std.bind_ok]
      exact hout
    · intro j hj
      rw [hpre j (by omega), hset_val, List.getElem?_set_ne (by omega)]
    · intro j hge hj8
      by_cases heq : j = idx.val
      · subst heq
        rw [hpre idx.val (by omega), hset_val,
          List.getElem?_set_self (by rw [key.property]; exact hlt32)]
        have hlen_o : idx.val < octets.val.length := by rw [octets.property]; exact hlt8'
        rw [List.getElem?_eq_getElem hlen_o, hbv]
      · exact hmid j (by omega) hj8
    · intro j hj8
      rw [hpost j hj8, hset_val, List.getElem?_set_ne (by omega)]

/-- `fictionet_stack.key_of_seed` never panics for any `u64` seed, placing
`seed.to_le_bytes()` in bytes `0..8` and zeros in bytes `8..32`. -/
theorem key_of_seed_spec (seed : U64) :
    ∃ key, fictionet_stack.key_of_seed seed = ok key ∧
      key.val.take 8 = (core.num.U64.to_le_bytes seed).val ∧
      key.val.drop 8 = List.replicate 24 0#u8 := by
  unfold fictionet_stack.key_of_seed
  set z := Std.Array.repeat 32#usize 0#u8
  set oct := core.num.U64.to_le_bytes seed
  obtain ⟨out, hout, _, hmid, hpost⟩ := key_of_seed_loop_spec 8 z oct 0#usize rfl
  refine ⟨out, ?_, ?_, ?_⟩
  · simp only [lift, Std.bind_tc_ok, Std.bind_ok]
    exact hout
  · apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    by_cases hj : j < 8
    · simp only [hj, ↓reduceIte]
      exact hmid j (Nat.zero_le _) hj
    · simp only [hj, ↓reduceIte]
      have hge : 8 ≤ j := by omega
      exact (List.getElem?_eq_none (by rw [oct.property]; exact hge)).symm
  · have hz_val : z.val = List.replicate 32 0#u8 := rfl
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop]
    by_cases hj : j < 24
    · rw [hpost (8 + j) (by omega), hz_val,
        List.getElem?_replicate, List.getElem?_replicate]
      have h1 : 8 + j < 32 := by omega
      simp [h1, hj]
    · have h1 : 32 ≤ 8 + j := by omega
      rw [List.getElem?_eq_none (by rw [out.property]; exact h1),
        List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

#print axioms key_of_seed_spec

/-! ## 2. `IpArena` storage laws and `Stack.new` constructor decomposition -/

abbrev LinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8

abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)

abbrev ArrayLinkArenas :=
  fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)

abbrev IpMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000

abbrev ArrayIp :=
  fictionet_layer_ip.Ip IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 7280#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize)

abbrev ArrayIpArenas :=
  fictionet_layer_ip.memory.Arenas IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 7280#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize)

/-- Every fixed-size `Std.Array α n` satisfies `Machines.Storage.SliceLawful`. -/
theorem array_sliceLawful (α : Type) (n : Usize) :
    Machines.Storage.SliceLawful
      (Std.Array.Insts.CoreConvertAsRefSlice α n)
      (Std.Array.Insts.CoreConvertAsMutSlice α n) := by
  intro x
  refine ⟨x.to_slice, LinkLayerState.arrayMutBack x, rfl, LinkLayerState.array_as_mut_eq x, ?_⟩
  intro s' hs'
  have hlen : s'.val.length = n.val := by
    simpa [Slice.length, Std.Array.val_to_slice, x.property] using hs'
  have hval := LinkLayerState.arrayMutBack_val x s' hlen
  have heq : (LinkLayerState.arrayMutBack x s').to_slice = s' := by
    rw [Slice.eq_iff, Std.Array.val_to_slice]
    exact hval
  change ok (LinkLayerState.arrayMutBack x s').to_slice = ok s'
  rw [heq]

/-- Empty slice helper for `Ip.build` initial address and multicast group lists. -/
def emptySlice (α : Type) : Slice α :=
  Slice.from [] (by simp)

/-- Fixed zeroed `IpArenas` constructed inside `fictionet_stack.ip_layer`. -/
def stackIpArenas : ArrayIpArenas :=
  { addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
    addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
    routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
    routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
    slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
    reassembly := Std.Array.repeat 7280#usize 0#u8
    messages := Std.Array.repeat 2#usize fictionet_layer_ip.icmp.NO_MESSAGE
    message_bytes := Std.Array.repeat 3000#usize 0#u8 }

/-- Fixed `Limits` constructed inside `fictionet_stack.ip_layer`. -/
def stackIpLimits : fictionet_layer_ip.memory.Limits :=
  { addresses4 := 4#usize
    addresses6 := 4#usize
    routes4 := 8#usize
    routes6 := 8#usize
    slots := 4#usize
    data_max := 1504#usize
    messages := 2#usize
    message_bytes := 1500#usize }

/-- Initial `fictionet_layer_ip.Config` built by `Config.new mtu`. -/
def stackIpConfig (mtu : Usize) : fictionet_layer_ip.Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := mtu
    reassembly_timeout_ms := 60000#u64
    any_ip := false }

private theorem link_new_initial_fields
    (arenas : ArrayLinkArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (seed : U64) (link : ArrayLink)
    (hnew : fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address seed = ok (some link)) :
    link.addresses_len = 0#usize ∧
    link.ipv4_broadcasts = Std.Array.repeat 5#usize 0#u32 ∧
    link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR ∧
    link.nd.own_len = 0#usize ∧
    link.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 ∧
    link.owed_up_len = 0#usize ∧
    link.now = 0#u64 ∧
    link.arp_due = core.num.U64.MAX := by
  unfold fictionet_layer_link.Link.new at hnew
  obtain ⟨l, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨bfit, _, hnew⟩ := bind_eq_ok_elim hnew
  cases bfit with
  | false => simp at hnew
  | true =>
    simp only [↓reduceIte] at hnew
    obtain ⟨b1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i0, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i2, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i3, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i4, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i5, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i6, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i7, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i8, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i9, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i10, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i11, _, hnew⟩ := bind_eq_ok_elim hnew
    split at hnew
    · simp at hnew
    · obtain ⟨nd0, hnd, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨⟨s_nb, back_nb⟩, hmut_nb, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨s1_nb, hfill_nb, hnew⟩ := bind_eq_ok_elim hnew
      simp only [Result.ok.injEq, Option.some.injEq] at hnew
      subst hnew
      have hmut_eq : (s_nb, back_nb) = (arenas.neighbours.to_slice, LinkLayerState.arrayMutBack arenas.neighbours) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.neighbours
        change LinkMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours = _ at hmut_nb
        rw [LinkLayerState.mem_nb_mut, hm, Result.ok.injEq] at hmut_nb
        exact hmut_nb.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_eq
      obtain ⟨nb_filled, hnb_ok, _, hnb_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.Neighbour.Insts.CoreCloneClone
          arenas.neighbours.to_slice fictionet_layer_link.NO_NEIGHBOUR
          (LinkLayerState.nb_clone_eq fictionet_layer_link.NO_NEIGHBOUR))
      rw [hnb_ok, Result.ok.injEq] at hfill_nb
      subst hfill_nb
      simp only [Slice.length, Std.Array.val_to_slice, arenas.neighbours.property] at hnb_val
      have hnb_rep : (LinkLayerState.arrayMutBack arenas.neighbours nb_filled).val =
          List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hnb_val]; simp)]
        simpa using hnb_val
      unfold fictionet_layer_link.nd.Nd.new at hnd
      obtain ⟨st_seed, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨rm, st'⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_own, back_own⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_own, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_cache, back_cache⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_cache, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_rt, back_rt⟩, hmut_rt, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_rt, hfill_rt, hnd⟩ := bind_eq_ok_elim hnd
      simp only [Result.ok.injEq] at hnd
      subst hnd
      have hmut_rt_eq : (s_rt, back_rt) = (arenas.routers6.to_slice, LinkLayerState.arrayMutBack arenas.routers6) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.routers6
        rw [LinkLayerState.mem_routers_mut, hm, Result.ok.injEq] at hmut_rt
        exact hmut_rt.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_rt_eq
      obtain ⟨rt_filled, hrt_ok, _, hrt_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.nd.Router6.Insts.CoreCloneClone
          arenas.routers6.to_slice fictionet_layer_link.nd.NO_ROUTER6
          (LinkLayerState.router6_clone_eq fictionet_layer_link.nd.NO_ROUTER6))
      rw [hrt_ok, Result.ok.injEq] at hfill_rt
      subst hfill_rt
      simp only [Slice.length, Std.Array.val_to_slice, arenas.routers6.property] at hrt_val
      have hrt_rep : (LinkLayerState.arrayMutBack arenas.routers6 rt_filled).val =
          List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hrt_val]; simp)]
        simpa using hrt_val
      exact ⟨rfl, rfl, hnb_rep, rfl, hrt_rep, rfl, rfl, rfl⟩

private theorem set_ipv4_broadcasts_noop_on_fresh (link : ArrayLink)
    (hbcast : link.ipv4_broadcasts = Std.Array.repeat 5#usize 0#u32)
    (hnb : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR)
    (harp : link.arp_due = core.num.U64.MAX) :
    fictionet_layer_link.Link.set_ipv4_broadcasts LinkMem link (Std.Array.repeat 5#usize 0#u32) =
      ok link := by
  have hno_nb : fictionet_layer_link.NO_NEIGHBOUR.address = 0#u32 ∧
      fictionet_layer_link.NO_NEIGHBOUR.kept = .Empty ∧
      fictionet_layer_link.NO_NEIGHBOUR.want = .No := by
    unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl, rfl⟩
  have hb0 : ∀ (l : ArrayLink),
      fictionet_layer_link.Link.broadcast4 LinkMem l 0#u32 = ok false := by
    intro l
    unfold fictionet_layer_link.Link.broadcast4
    have hne_max : ¬ (0#u32 = core.num.U32.MAX) := by decide +revert
    have hand : ((0#u32 &&& 3#u32) != 3#u32) = true := by decide +revert
    simp [hne_max, lift, hand]
  have hlen_nb : ∀ (l : ArrayLink),
      fictionet_layer_link.Link.neighbours_len LinkMem l = ok 8#usize := by
    intro l
    unfold fictionet_layer_link.Link.neighbours_len
    change (do let s ← ok l.neighbours.to_slice; ok (Slice.len s)) = ok 8#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, l.neighbours.property]
  have hloop_bcast : ∀ (rem : Nat) (idx : Usize), idx.val + rem = 8 →
      fictionet_layer_link.Link.set_ipv4_broadcasts_loop LinkMem
        link.medium link.address link.addresses link.addresses_len
        (Std.Array.repeat 5#usize 0#u32) link.neighbours link.keep_ms
        link.nd link.owed link.owed_start link.owed_len link.owed_up
        link.owed_up_start link.owed_up_len link.now link.due link.unheld_since
        link.arp_due idx = ok link.neighbours := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have hnot : ¬ (idx < 8#usize) := by intro hlt; have : idx.val < 8 := hlt; omega
      rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop]
      rw [hlen_nb, Std.bind_ok]
      simp [hnot]
    | succ rem ih =>
      intro idx hsum
      have hlt8 : idx.val < 8 := by omega
      have hlt_u : idx < 8#usize := hlt8
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec
        (Slice.index_usize_spec link.neighbours.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, link.neighbours.property]; exact hlt8))
      have hn1v' : n1 = link.neighbours.val[idx.val]'(by rw [link.neighbours.property]; exact hlt8) := by
        simpa [Std.Array.val_to_slice] using hn1v
      have hn1_eq : n1 = fictionet_layer_link.NO_NEIGHBOUR := by
        have hget : link.neighbours.val[idx.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [link.neighbours.property]; exact hlt8), hn1v']
        rw [hnb, List.getElem?_replicate] at hget
        simp only [hlt8, ↓reduceIte, Option.some.injEq] at hget
        exact hget.symm
      obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1_eq : idx1.val = idx.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl; omega
      have href_nb : Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.neighbours =
          ok link.neighbours.to_slice := rfl
      rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop]
      rw [hlen_nb, Std.bind_ok]
      simp only [hlt_u, ↓reduceIte]
      rw [href_nb, Std.bind_ok, hn1, Std.bind_ok, hn1_eq, hno_nb.1, hb0, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hidx1, Std.bind_ok]
      exact ih idx1 (by omega)
  have hloop_arp : ∀ (rem : Nat) (idx : Usize), idx.val + rem = 8 →
      fictionet_layer_link.Link.next_arp_loop LinkMem
        link.medium link.address link.addresses link.addresses_len
        (Std.Array.repeat 5#usize 0#u32) link.neighbours link.keep_ms
        link.nd link.owed link.owed_start link.owed_len link.owed_up
        link.owed_up_start link.owed_up_len link.now link.due link.unheld_since
        link.arp_due 8#usize core.num.U64.MAX idx = ok core.num.U64.MAX := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have hnot : ¬ (idx < 8#usize) := by intro hlt; have : idx.val < 8 := hlt; omega
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp [hnot]
    | succ rem ih =>
      intro idx hsum
      have hlt8 : idx.val < 8 := by omega
      have hlt_u : idx < 8#usize := hlt8
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec
        (Slice.index_usize_spec link.neighbours.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, link.neighbours.property]; exact hlt8))
      have hn1v' : n1 = link.neighbours.val[idx.val]'(by rw [link.neighbours.property]; exact hlt8) := by
        simpa [Std.Array.val_to_slice] using hn1v
      have hn1_eq : n1 = fictionet_layer_link.NO_NEIGHBOUR := by
        have hget : link.neighbours.val[idx.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [link.neighbours.property]; exact hlt8), hn1v']
        rw [hnb, List.getElem?_replicate] at hget
        simp only [hlt8, ↓reduceIte, Option.some.injEq] at hget
        exact hget.symm
      obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1_eq : idx1.val = idx.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl; omega
      have href_nb : Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.neighbours =
          ok link.neighbours.to_slice := rfl
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp only [hlt_u, ↓reduceIte]
      rw [href_nb, Std.bind_ok, hn1, Std.bind_ok, hn1_eq, hno_nb.2.1, hno_nb.2.2]
      simp only [Std.bind_ok, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hidx1]
      exact ih idx1 (by omega)
  unfold fictionet_layer_link.Link.set_ipv4_broadcasts fictionet_layer_link.Link.next_arp
  rw [hloop_bcast 8 0#usize rfl]
  simp only [Std.bind_tc_ok, Std.bind_ok, hlen_nb, hloop_arp 8 0#usize rfl]
  cases link
  simp_all

private theorem default_router_zero_of_empty (nd_st : fictionet_layer_link.nd.Nd
    fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize))
    (hrt : nd_st.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {out : U128}
    (hok : fictionet_layer_link.nd.Nd.default_router LinkMem nd_st = ok out) :
    out = 0#u128 := by
  have hno_rt : fictionet_layer_link.nd.NO_ROUTER6.address = 0#u128 := by
    unfold fictionet_layer_link.nd.NO_ROUTER6; rfl
  have hlen_rt : fictionet_layer_link.nd.Nd.routers_len LinkMem nd_st = ok 2#usize := by
    unfold fictionet_layer_link.nd.Nd.routers_len
    change (do let s ← ok nd_st.routers.to_slice; ok (Slice.len s)) = ok 2#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hreach_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.reachable_router_loop LinkMem nd_st 2#usize idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok_elim hcall
      have hs_eq : s = nd_st.routers.to_slice := by
        change LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref nd_st.routers = ok s at hs
        rw [LinkLayerState.mem_routers_ref, Result.ok.injEq] at hs
        exact hs.symm
      subst hs_eq
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      obtain ⟨o_res, _, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hr_addr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  have hany_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.any_router_loop nd_st.routers.to_slice idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp [hlen_sl, hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp only [hlen_sl, hlt_u, ↓reduceIte] at hcall
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      simp only [hr_addr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  unfold fictionet_layer_link.nd.Nd.default_router
    fictionet_layer_link.nd.Nd.reachable_router at hok
  rw [hlen_rt, Std.bind_ok] at hok
  obtain ⟨reach, hreach, hok⟩ := bind_eq_ok_elim hok
  have hr0 := hreach_zero 2 0#usize reach rfl hreach
  subst hr0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  unfold fictionet_layer_link.nd.Nd.any_router at hok
  rw [LinkLayerState.mem_routers_ref, Std.bind_ok] at hok
  exact hany_zero 2 0#usize out rfl hok

private theorem ip_new_initial_fields (mtu : Usize) (ip : ArrayIp)
    (hnew : fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu) stackIpLimits stackIpArenas =
      ok (some ip)) :
    ip.host.v4_len = 0#usize ∧
    ip.host.v6_len = 0#usize ∧
    ip.host.config = stackIpConfig mtu ∧
    ip.host.icmp.len = 0#usize ∧
    ip.host.routes4_len = 0#usize ∧ ip.host.routes6_len = 0#usize ∧
    ip.host.last4 = (0#u32, none) ∧ ip.host.last4_until = core.num.U64.MAX ∧
    ip.host.last6 = (0#u128, 0#u128, none) ∧ ip.host.last6_until = core.num.U64.MAX := by
  unfold fictionet_layer_ip.Ip.new at hnew
  obtain ⟨need, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨bfit, _, hnew⟩ := bind_eq_ok_elim hnew
  cases bfit with
  | false => simp at hnew
  | true =>
    simp only [↓reduceIte] at hnew
    obtain ⟨owed, howed, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨h, hh, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨r, _, hnew⟩ := bind_eq_ok_elim hnew
    simp only [Result.ok.injEq, Option.some.injEq] at hnew
    subst hnew
    unfold fictionet_layer_ip.icmp.Icmp.new at howed
    obtain ⟨_, _, howed⟩ := bind_eq_ok_elim howed
    obtain ⟨_, _, howed⟩ := bind_eq_ok_elim howed
    simp only [Result.ok.injEq] at howed
    unfold fictionet_layer_ip.Host.new at hh
    obtain ⟨lim0, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨pm0, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    obtain ⟨_, _, hh⟩ := bind_eq_ok_elim hh
    simp only [Result.ok.injEq] at hh
    subst hh
    subst howed
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ip_build_of_ip_new_and_configured (mtu : Usize) (ip ip_cfg : ArrayIp)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (hmtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (hnew : fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu) stackIpLimits stackIpArenas =
      ok (some ip))
    (hcfg : fictionet_layer_ip.Ip.configured IpMem ip = ok ip_cfg) :
    fictionet_layer_ip.Ip.build IpMem (stackIpConfig mtu) stackIpLimits stackIpArenas
      (emptySlice fictionet_layer_ip.Cidr4)
      (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32)
      (emptySlice U128) = ok (some ip_cfg) := by
  have hlo : 576 ≤ mtu.val := by
    unfold FictionetSpec.Ip.ipv4MinReassembly at hmtu_lo; exact hmtu_lo
  have hhi : mtu.val ≤ 1500 := by
    have hm : fictionet_layer_ip.icmp.MESSAGE_MAX.val = 1500 := by
      unfold fictionet_layer_ip.icmp.MESSAGE_MAX; rfl
    omega
  unfold fictionet_layer_ip.Ip.build
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  rw [hhalf64, Std.bind_ok]
  have h1 : (((((stackIpConfig mtu).hop_limit = 0#u8) ||
      ((stackIpConfig mtu).reassembly_timeout_ms = 0#u64)) ||
      ((stackIpConfig mtu).reassembly_timeout_ms > half64))) = false := by
    have hnot_gt : ¬ ((stackIpConfig mtu).reassembly_timeout_ms > half64) := by
      intro hgt
      have hlt : half64.val < 60000 := hgt
      have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
      have h2_64 : (2#u64 : U64).val = 2 := rfl
      rw [hhalf64v, hmax64, h2_64] at hlt
      omega
    have ha : decide ((stackIpConfig mtu).hop_limit = 0#u8) = false := rfl
    have hb : decide ((stackIpConfig mtu).reassembly_timeout_ms = 0#u64) = false := rfl
    have hc : decide ((stackIpConfig mtu).reassembly_timeout_ms > half64) = false :=
      decide_eq_false hnot_gt
    simp only [ha, hb, hc, Bool.or_self]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  have his_empty : core.slice.Slice.is_empty (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
    unfold core.slice.Slice.is_empty emptySlice
    simp [Slice.len]
  rw [his_empty, Std.bind_ok]
  simp only [↓reduceIte, Std.bind_ok]
  have h2 : (((stackIpConfig mtu).mtu < 576#usize) ||
      ((stackIpConfig mtu).mtu > fictionet_layer_ip.LENGTH_MAX)) = false := by
    have hlmax : fictionet_layer_ip.LENGTH_MAX.val = 65535 := by
      unfold fictionet_layer_ip.LENGTH_MAX; rfl
    have ha : decide ((stackIpConfig mtu).mtu < 576#usize) = false :=
      decide_eq_false (fun hlt => by have hlt' : mtu.val < 576 := hlt; omega)
    have hb : decide ((stackIpConfig mtu).mtu > fictionet_layer_ip.LENGTH_MAX) = false :=
      decide_eq_false (fun hgt => by have hgt' : fictionet_layer_ip.LENGTH_MAX.val < mtu.val := hgt; omega)
    simp only [ha, hb, Bool.or_self]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide +revert))
  rw [hhalfU, Std.bind_ok]
  have h3 : ((stackIpLimits.messages = 0#usize) || (stackIpLimits.messages > halfU)) = false := by
    have hmaxU : core.num.Usize.MAX.val = Usize.max := by
      unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
    have hge : 2 ≤ halfU.val := by
      have := Usize.cMax_bound
      have h2v : (2#usize : Usize).val = 2 := rfl
      rw [hhalfUv, hmaxU, h2v]; scalar_tac
    have ha : decide (stackIpLimits.messages = 0#usize) = false := rfl
    have hb : decide (stackIpLimits.messages > halfU) = false :=
      decide_eq_false (fun hgt => by have : halfU.val < 2 := hgt; omega)
    simp only [ha, hb, Bool.or_self]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have h4 : ((stackIpLimits.message_bytes < (stackIpConfig mtu).mtu) ||
      (stackIpLimits.message_bytes > fictionet_layer_ip.LENGTH_MAX)) = false := by
    have hlmax : fictionet_layer_ip.LENGTH_MAX.val = 65535 := by
      unfold fictionet_layer_ip.LENGTH_MAX; rfl
    have ha : decide (stackIpLimits.message_bytes < (stackIpConfig mtu).mtu) = false :=
      decide_eq_false (fun hlt => by have hlt' : 1500 < mtu.val := hlt; omega)
    have hb : decide (stackIpLimits.message_bytes > fictionet_layer_ip.LENGTH_MAX) = false :=
      decide_eq_false (fun hgt => by have hgt' : fictionet_layer_ip.LENGTH_MAX.val < 1500 := hgt; omega)
    simp only [ha, hb, Bool.or_self]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨emtu, hemtu, hemtuv⟩ : ∃ emtu : Usize,
      (if (stackIpConfig mtu).mtu > 576#usize then ok (stackIpConfig mtu).mtu else ok 576#usize) =
        ok emtu ∧ emtu.val ≤ 1500 := by
    by_cases hgt : mtu > 576#usize
    · exact ⟨mtu, by simp [stackIpConfig, hgt], hhi⟩
    · have h576 : (576#usize : Usize).val ≤ 1500 := by scalar_tac
      exact ⟨576#usize, by simp [stackIpConfig, hgt], h576⟩
  rw [hemtu, Std.bind_ok]
  have hnew_copy := hnew
  unfold fictionet_layer_ip.Ip.new at hnew_copy
  obtain ⟨lay, hlay, _⟩ := bind_eq_ok_elim hnew_copy
  have hdm : lay.data_max = 1504#usize := by
    have hlay0 := hlay
    unfold fictionet_layer_ip.memory.layout fictionet_layer_ip.reasm.DATA_MAX stackIpLimits at hlay0
    have hnot_cap : ¬ (1504#usize > 65472#usize) := by decide +revert
    simp only [hnot_cap, ↓reduceIte] at hlay0
    obtain ⟨capped, hcap, hlay0⟩ := bind_eq_ok_elim hlay0
    simp only [Result.ok.injEq] at hcap
    subst hcap
    obtain ⟨q, hq, hlay0⟩ := bind_eq_ok_elim hlay0
    obtain ⟨q', hq', hq'v⟩ := ok_of_spec
      (Usize.div_spec (x := 1504#usize) (y := 8#usize) (by scalar_tac))
    rw [hq', Result.ok.injEq] at hq; subst hq
    have hq'_eq : q' = 188#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    subst hq'_eq
    obtain ⟨m, hm, hlay0⟩ := bind_eq_ok_elim hlay0
    obtain ⟨m', hm', hm'v⟩ := ok_of_spec
      (Usize.mul_spec (x := 188#usize) (y := 8#usize) (by scalar_tac))
    rw [hm', Result.ok.injEq] at hm; subst hm
    have hm'_eq : m' = 1504#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    subst hm'_eq
    obtain ⟨_, _, hlay0⟩ := bind_eq_ok_elim hlay0
    obtain ⟨_, _, hlay0⟩ := bind_eq_ok_elim hlay0
    obtain ⟨_, _, hlay0⟩ := bind_eq_ok_elim hlay0
    simp only [Result.ok.injEq] at hlay0
    rw [← hlay0]
  rw [hlay, Std.bind_ok]
  have hh20 : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  rw [hdm, hh20]
  obtain ⟨sum_dm, hsum_dm, hsum_dmv⟩ := ok_of_spec
    (Usize.add_spec (x := 1504#usize) (y := 20#usize) (by scalar_tac))
  rw [hsum_dm, Std.bind_ok]
  have h5 : ((stackIpLimits.slots = 0#usize) || (sum_dm < emtu)) = false := by
    have ha : decide (stackIpLimits.slots = 0#usize) = false := rfl
    have hb : decide (sum_dm < emtu) = false :=
      decide_eq_false (fun hlt => by have : sum_dm.val < emtu.val := hlt; scalar_tac)
    simp only [ha, hb, Bool.or_self]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  have hany : (stackIpConfig mtu).any_ip = false := rfl
  simp only [hany, Bool.false_eq_true, ↓reduceIte]
  have hvalid : fictionet_layer_ip.Ip.addrs_valid IpMem
      (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
    unfold fictionet_layer_ip.Ip.addrs_valid
    have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (emptySlice fictionet_layer_ip.Cidr4) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
      simp [emptySlice, Slice.len]
    have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (emptySlice fictionet_layer_ip.Cidr6) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
      simp [emptySlice, Slice.len]
    rw [hl0, Std.bind_ok, hl1]
  rw [hvalid, Std.bind_ok]
  simp only [↓reduceIte, hnew, Std.bind_ok]
  have hb0 : fictionet_layer_ip.Ip.build_loop0 IpMem (emptySlice fictionet_layer_ip.Cidr4) ip true 0#usize = ok (ip, true) := by
    rw [fictionet_layer_ip.Ip.build_loop0]; simp [emptySlice, Slice.len]
  have hb1 : fictionet_layer_ip.Ip.build_loop1 IpMem (emptySlice fictionet_layer_ip.Cidr6) ip true 0#usize = ok (ip, true) := by
    rw [fictionet_layer_ip.Ip.build_loop1]; simp [emptySlice, Slice.len]
  have hb2 : fictionet_layer_ip.Ip.build_loop2 IpMem (emptySlice U32) ip true 0#usize = ok (ip, true) := by
    rw [fictionet_layer_ip.Ip.build_loop2]; simp [emptySlice, Slice.len]
  have hb3 : fictionet_layer_ip.Ip.build_loop3 IpMem (emptySlice U128) ip true 0#usize = ok (ip, true) := by
    rw [fictionet_layer_ip.Ip.build_loop3]; simp [emptySlice, Slice.len]
  have hs : (do
      let (ip1', ok1) ← fictionet_layer_ip.Ip.build_loop0 IpMem (emptySlice fictionet_layer_ip.Cidr4) ip true 0#usize
      let (ip2', ok2) ← fictionet_layer_ip.Ip.build_loop1 IpMem (emptySlice fictionet_layer_ip.Cidr6) ip1' ok1 0#usize
      let (ip3', ok3) ← fictionet_layer_ip.Ip.build_loop2 IpMem (emptySlice U32) ip2' ok2 0#usize
      let (ip4', ok4) ← fictionet_layer_ip.Ip.build_loop3 IpMem (emptySlice U128) ip3' ok3 0#usize
      if ok4 then do let ip5' ← fictionet_layer_ip.Ip.configured IpMem ip4'; ok (some ip5') else ok none)
      ⦃ r => r = some ip_cfg ⦄ := by
    have s0 : fictionet_layer_ip.Ip.build_loop0 IpMem (emptySlice fictionet_layer_ip.Cidr4) ip true 0#usize ⦃ p => p = (ip, true) ⦄ := by rw [hb0]; simp
    have s1 : fictionet_layer_ip.Ip.build_loop1 IpMem (emptySlice fictionet_layer_ip.Cidr6) ip true 0#usize ⦃ p => p = (ip, true) ⦄ := by rw [hb1]; simp
    have s2 : fictionet_layer_ip.Ip.build_loop2 IpMem (emptySlice U32) ip true 0#usize ⦃ p => p = (ip, true) ⦄ := by rw [hb2]; simp
    have s3 : fictionet_layer_ip.Ip.build_loop3 IpMem (emptySlice U128) ip true 0#usize ⦃ p => p = (ip, true) ⦄ := by rw [hb3]; simp
    have sc : fictionet_layer_ip.Ip.configured IpMem ip ⦃ x => x = ip_cfg ⦄ := by rw [hcfg]; simp
    step with s0 as ⟨_, _, e1, e2⟩; subst e1; subst e2
    step with s1 as ⟨_, _, e1, e2⟩; subst e1; subst e2
    step with s2 as ⟨_, _, e1, e2⟩; subst e1; subst e2
    step with s3 as ⟨_, _, e1, e2⟩; subst e1; subst e2
    simp only [↓reduceIte]
    step with sc as ⟨_, e⟩; exact congrArg some e
  obtain ⟨r, hr, rfl⟩ := ok_of_spec hs
  exact hr

private abbrev ArrayIpHost :=
  fictionet_layer_ip.Host IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 7280#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize)

private theorem config_gw6_zero_id (c : fictionet_layer_ip.Config) (h : c.gateway6 = 0#u128) :
    { c with gateway6 := 0#u128 } = c := by
  cases c; dsimp only at h; subst h; rfl

private theorem host_v4_zero_id (h : ArrayIpHost) (hv4 : h.v4_len = 0#usize) :
    { h with v4_len := 0#usize } = h := by
  cases h; dsimp only at hv4; subst hv4; rfl

private theorem host_v6_zero_id (h : ArrayIpHost) (hv6 : h.v6_len = 0#usize) :
    { h with v6_len := 0#usize } = h := by
  cases h; dsimp only at hv6; subst hv6; rfl

private theorem host_gw6_zero_id (h : ArrayIpHost)
    (hgw6 : h.config.gateway6 = 0#u128)
    (hl6 : h.last6 = (0#u128, 0#u128, none))
    (hl6u : h.last6_until = core.num.U64.MAX) :
    { h with
      config := { h.config with gateway6 := 0#u128 },
      last6 := (0#u128, 0#u128, none),
      last6_until := core.num.U64.MAX } = h := by
  cases h
  dsimp only at hgw6 hl6 hl6u ⊢
  rw [config_gw6_zero_id _ hgw6, hl6, hl6u]

private theorem stack_configure6_preserves (s : Stack)
    (hv6 : s.ip.host.v6_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hcfg_gw6 : s.ip.host.config.gateway6 = 0#u128)
    (hl6 : s.ip.host.last6 = (0#u128, 0#u128, none))
    (hl6u : s.ip.host.last6_until = core.num.U64.MAX)
    (ha6_len : s.addrs6_len = 0#usize)
    (hgw6 : s.gateway6 = 0#u128)
    (hrt : s.link.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {self1 : Stack}
    (hc6 : Stack.configure6 s = ok self1) :
    self1.link = s.link ∧ self1.ip = s.ip ∧ self1.last_now = s.last_now := by
  unfold Stack.configure6 at hc6
  obtain ⟨host_c6, hc6_loop_call, hc6⟩ := bind_eq_ok_elim hc6
  have hc6_loop : Stack.configure6_loop s.addrs6 0#usize s.link s.ip.host 0#usize = ok s.ip.host := by
    rw [Stack.configure6_loop]; simp
  rw [ha6_len, host_v6_zero_id s.ip.host hv6, hc6_loop, Result.ok.injEq] at hc6_loop_call
  subst hc6_loop_call
  obtain ⟨⟨link_c6, gw_c6⟩, hpair_rt, hc6⟩ := bind_eq_ok_elim hc6
  simp only [hgw6, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpair_rt
  obtain ⟨def_rt, hdef_rt, hpair_rt⟩ := bind_eq_ok_elim hpair_rt
  have hrt0 := default_router_zero_of_empty s.link.nd hrt hdef_rt
  subst hrt0
  have hpair_eq := TcpLayerArrive.ok_inj hpair_rt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair_eq
  obtain ⟨host1, hhost1, hc6⟩ := bind_eq_ok_elim hc6
  simp only [hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hhost1
  rw [host_gw6_zero_id s.ip.host hcfg_gw6 hl6 hl6u] at hhost1
  subst hhost1
  obtain ⟨⟨v4_src, v6_src⟩, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨a_all, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨s4, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨s6, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨base_h, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨gw4_u, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_1, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_2, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_3, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_4, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_5, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_6, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_7, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_8, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_9, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_10, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_11, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨extra_h, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_12, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_13, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_14, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_15, _, hc6⟩ := bind_eq_ok_elim hc6
  obtain ⟨r_16, _, hc6⟩ := bind_eq_ok_elim hc6
  have hself1_eq := TcpLayerArrive.ok_inj hc6
  rw [← hself1_eq]
  refine ⟨rfl, ?_, rfl⟩
  cases s.ip; rfl

/-- **`Stack.new` ↔ `Link.new` + `Ip.build` constructor decomposition**:
whenever `Stack.new medium address mtu seed 0#u64 = ok (some st)` and `mtu` lies
in `[ipv4MinReassembly, MESSAGE_MAX]`, `st.link` is built by `Link.new` on
`Config.DEFAULT` and `st.ip` is built by `Ip.build` on `stackIpConfig mtu` with
empty initial CIDR/group slices. -/
theorem stack_new_parts
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (seed : U64)
    (st : Stack)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (hmtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (start : Stack.new medium address mtu seed 0#u64 = ok (some st)) :
    (∃ larenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address seed = ok (some st.link)) ∧
    fictionet_layer_ip.Ip.build IpMem (stackIpConfig mtu) stackIpLimits stackIpArenas
      (emptySlice fictionet_layer_ip.Cidr4)
      (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32)
      (emptySlice U128) = ok (some st.ip) ∧
    st.last_now = 0#u64 := by
  unfold Stack.new at start
  obtain ⟨o_link, hll, start⟩ := bind_eq_ok_elim start
  cases o_link with
  | none => simp at start
  | some link =>
    simp only at start
    obtain ⟨o_ip, hipl, start⟩ := bind_eq_ok_elim start
    cases o_ip with
    | none => simp at start
    | some ip =>
      simp only at start
      unfold link_layer at hll
      obtain ⟨larenas, hlarenas, hlink_new⟩ := bind_eq_ok_elim hll
      obtain ⟨hl_alen, hl_bcast, hl_nb, hl_own, hl_rt, hl_up, hl_now, hl_arp⟩ :=
        link_new_initial_fields larenas medium address seed link hlink_new
      unfold ip_layer at hipl
      have hlim_eq : fictionet_layer_ip.memory.Limits.new
          fictionet_layer_ip.icmp.MESSAGE_MAX REASSEMBLY_DATA = ok stackIpLimits := by
        unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.ADDRESSES
          fictionet_layer_ip.routes.ROUTES fictionet_layer_ip.reasm.SLOTS
          fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.icmp.MESSAGE_MAX
          REASSEMBLY_DATA stackIpLimits
        rfl
      have hcfg_eq : fictionet_layer_ip.Config.new mtu = ok (stackIpConfig mtu) := rfl
      rw [hlim_eq, Std.bind_ok, hcfg_eq, Std.bind_ok] at hipl
      change fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu) stackIpLimits stackIpArenas =
        ok (some ip) at hipl
      obtain ⟨hip_v4, hip_v6, hip_cfg, hip_icmp, hip_r4, hip_r6, hip_l4, hip_l4u, hip_l6, hip_l6u⟩ :=
        ip_new_initial_fields mtu ip hipl
      have hadv : fictionet_layer_link.Link.advance LinkMem link 0#u64 = ok link := by
        unfold fictionet_layer_link.Link.advance
        rw [Machines.call_time_eq, Machines.callNow_of_lt (by simp [U64.max_eq])]
        simp [hl_now]
      rw [hadv] at start
      simp only [Std.bind_ok] at start
      obtain ⟨stack_out, hconf, start⟩ := bind_eq_ok_elim start
      simp only [Result.ok.injEq, Option.some.injEq] at start
      subst start
      unfold Stack.configure at hconf
      have h5 : (0#usize < IFACE_MAX_ADDR_COUNT) = true := by
        unfold IFACE_MAX_ADDR_COUNT fictionet_layer_link.IPV4_BROADCASTS; decide +revert
      obtain ⟨len4, hlen4, hconf⟩ := bind_eq_ok_elim hconf
      have hlen4_0 : len4 = 0#usize := by
        simp only [h5, ↓reduceIte, Result.ok.injEq] at hlen4; exact hlen4.symm
      subst hlen4_0
      obtain ⟨len6, hlen6, hconf⟩ := bind_eq_ok_elim hconf
      have hlen6_0 : len6 = 0#usize := by
        simp only [h5, ↓reduceIte, Result.ok.injEq] at hlen6; exact hlen6.symm
      subst hlen6_0
      have hc0 : Stack.configure_loop0 link = ok
          (link.medium, link.address, link.addresses, link.addresses_len,
           link.ipv4_broadcasts, link.neighbours, link.keep_ms, link.nd, link.owed,
           link.owed_start, link.owed_len, link.owed_up, link.owed_up_start,
           link.owed_up_len, link.now, link.due, link.unheld_since, link.arp_due) := by
        rw [Stack.configure_loop0]
        simp [hl_alen]
      obtain ⟨⟨m0, a0, a1, i0, a2, a3, i1, n0, a4, i2, i3, a5, i4, i5, i6, i7, w0, i8⟩, hc0_call, hconf⟩ :=
        bind_eq_ok_elim hconf
      have hc1 : Stack.configure_loop1
          (Std.Array.repeat 5#usize fictionet_layer_ip.NO_CIDR4) 0#usize
          ip.host link (Std.Array.repeat 5#usize 0#u32) 0#usize =
          ok (ip.host, link, Std.Array.repeat 5#usize 0#u32) := by
        rw [Stack.configure_loop1]
        simp
      obtain ⟨⟨host0, link0, bcast1⟩, hc1_call, hconf⟩ := bind_eq_ok_elim hconf
      rw [hc0, Result.ok.injEq] at hc0_call
      rcases hc0_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [host_v4_zero_id ip.host hip_v4, hc1, Result.ok.injEq] at hc1_call
      rcases hc1_call with ⟨rfl, rfl, rfl⟩
      obtain ⟨link1, hbcast_call, hconf⟩ := bind_eq_ok_elim hconf
      rw [set_ipv4_broadcasts_noop_on_fresh link hl_bcast hl_nb hl_arp, Result.ok.injEq] at hbcast_call
      subst hbcast_call
      have hc2 : Stack.configure_loop2
          (Std.Array.repeat 5#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize =
          ok link := by
        rw [Stack.configure_loop2]
        simp
      obtain ⟨link2, hc2_call, hconf⟩ := bind_eq_ok_elim hconf
      rw [hc2, Result.ok.injEq] at hc2_call
      subst hc2_call
      have hc3 : Stack.configure_loop3
          (Std.Array.repeat 5#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize = ok
          (link.medium, link.address, link.addresses, link.addresses_len,
           link.ipv4_broadcasts, link.neighbours, link.keep_ms, link.nd.own,
           link.nd.own_len, link.nd.cache, link.nd.routers,
           link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms,
           link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
           link.nd.loopback, link.nd.solicitations, link.nd.solicit_at,
           link.nd.seed, link.nd.generation, link.nd.dests, link.nd.enabled,
           link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs, link.nd.ns_unheld,
           link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
           link.owed_up, link.owed_up_start, link.owed_up_len, link.now, link.due,
           link.unheld_since, link.arp_due) := by
        rw [Stack.configure_loop3]
        simp [hl_own]
      obtain ⟨⟨m1, a6, a7, i9, a8, a9, i10, a10, i11, a11, a12, i12, i13, i14, i15,
               i16, i17, l, i18, i19, i20, i21, a13, e, i22, i23, w1, w2, i24, a14, i25,
               i26, a15, i27, i28, i29, i30, w3, i31⟩, hc3_call, hconf⟩ :=
        bind_eq_ok_elim hconf
      have hip_gw4_id :
          ({ ip with host := { ip.host with config := { ip.host.config with gateway4 := 0#u32 } } } :
            ArrayIp) = ip := by
        cases ip with
        | mk hst rsm =>
          congr 1
          cases hst
          dsimp only at hip_cfg ⊢
          subst hip_cfg
          rfl
      have hhost_gw4_id :
          ({ ip.host with config := { ip.host.config with gateway4 := Routing.NONE.gateway4 } } :
            ArrayIpHost) = ip.host := by
        have none4 : Routing.NONE.gateway4 = 0#u32 := by unfold Routing.NONE; rfl
        rw [none4]
        exact congrArg (·.host) hip_gw4_id
      obtain ⟨host1, hinstall, hconf⟩ := bind_eq_ok_elim hconf
      rw [hhost_gw4_id, NetInstallRoutes.install_routes_none_id ip.host hip_r4 hip_r6 hip_l4 hip_l4u
        hip_l6 hip_l6u, Result.ok.injEq] at hinstall
      subst hinstall
      obtain ⟨ip_cfg, hip_configured, hconf⟩ := bind_eq_ok_elim hconf
      change fictionet_layer_ip.Ip.configured IpMem ip = ok ip_cfg at hip_configured
      rw [hc3, Result.ok.injEq] at hc3_call
      rcases hc3_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hip_cfg_props :
          ip_cfg.host.v6_len = 0#usize ∧
          ip_cfg.host.icmp.len = 0#usize ∧
          ip_cfg.host.config = stackIpConfig mtu ∧
          ip_cfg.host.last6 = (0#u128, 0#u128, none) ∧
          ip_cfg.host.last6_until = core.num.U64.MAX := by
        have hcopy := hip_configured
        unfold fictionet_layer_ip.Ip.configured at hcopy
        obtain ⟨⟨p1, _⟩, _, hcopy⟩ := bind_eq_ok_elim hcopy
        obtain ⟨m6, _, hcopy⟩ := bind_eq_ok_elim hcopy
        obtain ⟨⟨_, p2⟩, _, hcopy⟩ := bind_eq_ok_elim hcopy
        have hcopy_eq := TcpLayerArrive.ok_inj hcopy
        rw [← hcopy_eq]
        exact ⟨hip_v6, hip_icmp, hip_cfg, rfl, rfl⟩
      obtain ⟨hcfg_v6, hcfg_icmp, hcfg_c, hcfg_l6, hcfg_l6u⟩ := hip_cfg_props
      obtain ⟨self1, hc6, hconf⟩ := bind_eq_ok_elim hconf
      have hcfg_gw6 : ip_cfg.host.config.gateway6 = 0#u128 := by rw [hcfg_c]; rfl
      obtain ⟨hself1_link, hself1_ip, hself1_now⟩ :=
        stack_configure6_preserves _ hcfg_v6 hcfg_icmp hcfg_gw6 hcfg_l6 hcfg_l6u rfl (by unfold Routing.NONE; rfl) hl_rt hc6
      obtain ⟨self2, hself2, hconf⟩ := bind_eq_ok_elim hconf
      have hnot_up : ¬ (self1.link.owed_up_len > 0#usize) := by
        rw [hself1_link, hl_up]; decide +revert
      simp only [hnot_up, ↓reduceIte, Result.ok.injEq] at hself2
      subst hself2
      unfold Stack.sync_link_due at hconf
      have hst_fields : stack_out.link = self1.link ∧ stack_out.ip = self1.ip ∧ stack_out.last_now = self1.last_now := by
        by_cases hlt_due : self1.link.due < self1.link.arp_due
        · simp only [hlt_due, ↓reduceIte, Std.bind_ok] at hconf
          have heq := TcpLayerArrive.ok_inj hconf
          rw [← heq]; exact ⟨rfl, rfl, rfl⟩
        · simp only [hlt_due, ↓reduceIte, Std.bind_ok] at hconf
          have heq := TcpLayerArrive.ok_inj hconf
          rw [← heq]; exact ⟨rfl, rfl, rfl⟩
      rw [hst_fields.1, hself1_link, hst_fields.2.1, hself1_ip, hst_fields.2.2, hself1_now]
      exact ⟨⟨larenas, hlarenas, hlink_new⟩,
        ip_build_of_ip_new_and_configured mtu ip ip_cfg hmtu_lo hmtu_hi hipl hip_configured,
        rfl⟩

#print axioms stack_new_parts

/-! ## 3. Seam compatibility & `sizedDown` upgrade lemmas -/

/-- `Routed.protocol` on `Up Datagram Errored` is total for every upward IP record. -/
theorem routed_up_total {D E : Type} (x : fictionet_interface_datagrams.Up D E) :
    ∃ n, (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted D E).protocol x = ok n := by
  rcases x with ⟨_ | _⟩ | ⟨_, _⟩ <;> exact ⟨_, rfl⟩

/-- IP's `ipBackUp` refusal relation equals `pairBack Udp.Host.udpBack`. -/
theorem ipBackUp_eq_pairBack :
    RfcFormIpReading.ipBackUp = Machines.Calls.pairBack Udp.Host.udpBack := by
  funext why x
  apply propext
  cases why with
  | Neither b' =>
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack,
      fictionet_core.layer.PairRefusal.Neither.injEq]
    constructor
    · rintro (h | ⟨_, _, _, hc⟩)
      · exact h
      · cases hc
    · intro h; exact Or.inl h
  | Refused pu =>
    rcases pu with ⟨dg⟩
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack, Udp.Host.udpBack,
      fictionet_core.layer.PairRefusal.Refused.injEq,
      fictionet_interface_datagrams.PortUnreachable.mk.injEq]
    constructor
    · rintro (hc | ⟨pr, d, hx, rfl⟩)
      · cases hc
      · exact ⟨pr, hx⟩
    · rintro ⟨pr, hx⟩
      exact Or.inr ⟨pr, dg, hx, rfl⟩

/-- `TcpProtoSpec.HostCalls.tcpBack` and `Udp.Host.udpBack` are definitionally equal. -/
theorem tcpBack_eq_udpBack :
    TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack := rfl

/-- `Machines.Storage.SliceLawful` implies `TcpLayerTop`'s `lawfulOwedN` notation. -/
theorem lawfulOwed_of_sliceLawful {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    lawfulOwedN mem := by
  classical
  refine ⟨fun o => Classical.choose (hOwed o),
    fun o => (Classical.choose_spec (hOwed o)).choose_spec.1,
    fun o => ?_⟩
  let spec_o := (Classical.choose_spec (hOwed o)).choose_spec
  refine ⟨Classical.choose (Classical.choose_spec (hOwed o)), spec_o.2.1, ?_⟩
  intro x hx
  have hwb := spec_o.2.2 x hx
  have href_bx := (Classical.choose_spec (hOwed (Classical.choose (Classical.choose_spec (hOwed o)) x))).choose_spec.1
  exact TcpLayerArrive.ok_inj (href_bx.symm.trans hwb)

/-- Any `MeetsRfc` over a layer with `Rq = NoUnit` and `bound ≤ Usize.max`
upgrades from `sizedDown = True` to `szD` whenever `rd.down (.unit rq octets) o`
entails `szD rq octets.length`. -/
theorem meetsRfc_sizedDown_of_down
    {S E B U W D Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {r : Machines.Rfc E B U W D}
    {rd : Machines.Reading B U W D
      (Machines.Calls.Took Bl N)
      (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {szD : Rd → Nat → Prop}
    (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel)
    (hb : bound ≤ Usize.max)
    (hdown : ∀ rq octets o, rd.down (.unit rq octets) o → szD rq octets.length) :
    Machines.Calls.MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) szD where
  kept := hm.kept
  arrive := hm.arrive
  call := hm.call
  pull := hm.pull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := by
    intro s l h now hrel
    obtain ⟨o, s', es, hprep, hrel', hat, hsome, hnone⟩ := hm.prepare now hrel
    refine ⟨o, s', es, hprep, hrel', hat, fun hd ho => ?_, hnone⟩
    obtain ⟨hlen_b, _, hon, hemit, hunsent, hdef⟩ := hsome hd ho
    have hlen_max : hd.len.val ≤ Usize.max := Nat.le_trans hlen_b hb
    let z : Slice U8 :=
      Slice.from (List.replicate hd.len.val 0#u8)
        (by simp only [List.length_replicate]; exact hlen_max)
    have hz_len : z.length = hd.len.val := by simp [z, Slice.length]
    obtain ⟨s'', out', es', _, hout'_len, hrel'', _, _⟩ := hemit z hz_len
    have hkept_dn := (hm.kept hrel'').down
    have hdowns :
        Machines.Calls.downs (h ++ [.down (.unit hd.requested out'.val)]) =
          Machines.Calls.downs h ++ [.unit hd.requested out'.val] := by
      simp [Machines.Calls.downs, List.filterMap_append, Machines.Calls.Ev.asDown]
    rw [hdowns] at hkept_dn
    obtain ⟨o_dn, hrd_dn⟩ := forall2_snoc_left hkept_dn
    have hsz : szD hd.requested out'.val.length := hdown hd.requested out'.val o_dn hrd_dn
    have hval_len : out'.val.length = hd.len.val := by simpa [Slice.length] using hout'_len
    rw [hval_len] at hsz
    exact ⟨hlen_b, hsz, hon, hemit, hunsent, hdef⟩
  unblocked := hm.unblocked
  wake := hm.wake
  progress := hm.progress

theorem udpReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : Udp.Host.ToIp)
    (h : Udp.Host.udpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | send s => exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  | portUnreachable _ => cases h
  | advise _ _ _ _ => cases h

theorem tcpReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : TcpProtoSpec.HostCalls.tcpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ => exact h.2.2.2.1.symm
  | conn _ _ seg =>
    cases seg with
    | segment _ _ _ _ => exact h.2.2.2.2.2.2.2.1.symm
    | negativeAdvice => cases h

/-- Initial UDP `Recoverable [] 0` extracted directly from `MeetsRfc` + `Rel s₀ [] []`
(via `facts.Coherent` in `(Udp.Host.form Msg facts).Allowed []`). -/
theorem udp_recoverable_of_meetsRfc
    {S Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {facts : Udp.Host.Facts}
    {rd : Machines.Reading (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage)
      (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage)
      Udp.Host.Call Udp.Host.ToIp
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List (Udp.Host.Ev fictionet_interface_datagrams.IcmpMessage) →
      List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {sz : fictionet_core.layer.NoUnit → Nat → Prop} {szD : Rd → Nat → Prop}
    {s₀ : S}
    (hm : Machines.Calls.MeetsRfc m api
      (Udp.Host.form fictionet_interface_datagrams.IcmpMessage facts)
      rd bound back backUp Rel sz szD)
    (hstart : Rel s₀ [] []) :
    (Udp.Host.form fictionet_interface_datagrams.IcmpMessage facts).Recoverable [] 0 := by
  obtain ⟨q, hruns⟩ := (hm.kept hstart).allowed
  have hinit : facts.Coherent ∧ q = { host := { ports := [] } } := by
    generalize hl : ([] : List (Udp.Host.Ev fictionet_interface_datagrams.IcmpMessage)) = l at hruns
    cases hruns with
    | nil h0 => exact h0
    | snoc _ _ => simp at hl
  exact Udp.Host.form_recoverable_empty hinit.1

/-! ## 4. Four-layer stack assembly and `StackOnTime` -/

/-- Assembles the right-associated four-layer `StackState`
(`Chain Link (Chain Ip (Pair Tcp Udp))`) from `st : Stack`, `tcp₀`, and `udp₀`. -/
def netStackOf {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (st : Stack)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) :
    Machines.Calls.StackState
      ArrayLink
      ArrayIp
      (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)
      fictionet_interface_frames.Device
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))
      fictionet_interface_packets.Taken
      fictionet_interface_streams.tcp.TcpError
      fictionet_interface_datagrams_with_ports.RecvError
      (fictionet_interface_packets.Frame U32)
      (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_core.layer.NoUnit
      fictionet_core.layer.NoUnit
      fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal
      Unit
      (Option fictionet_layer_ip.Refused)
      Unit
      Unit :=
  { lower := st.link
    upper :=
      { lower := st.ip
        upper :=
          { first := tcp₀
            first_number := fictionet_layer_tcp.PROTOCOL
            second := udp₀
            second_number := fictionet_layer_udp.PROTOCOL
            turn := .First
            holder := .First }
        pending := .Nothing }
    pending := .Nothing }

/-- **Stack driven-run timeliness & joined-log form (`StackOnTime`)**:
in state `s` reached at clock `T` by a `DrivenReach` run, there exist combined
four-part RFC log `g` and outer boundary trace `H` such that:
1. Link and IP logs are joined (`Joined`), and IP is joined to the `(TCP, UDP)`
   transport pair (`JoinedPair`);
2. Outer wire frames and transport calls/answers in `H` match the link wire
   side and transport user sides (`belows`, `came`, `downs`, `aboves`, `outs`);
3. None of the four RFC specs (Link, IP, TCP, UDP) missed any deadline up to
   time `T` (`OnTimeAt` holds on all four projected logs). -/
def StackOnTime
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    (num : fictionet_core.layer.Routed Ab')
    (r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Machines.Reading B₁ U₁ W₁ D₁
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf))
    (r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Machines.Reading B₂ U₂ W₂ D₂
      (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur))
    (r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Machines.Reading B₃ U₃ W₃ D₃
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf'))
    (r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Machines.Reading B₄ U₄ W₄ D₄
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf'))
    (s : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB)
    (T : Nat) : Prop :=
  ∃ (g : List (Machines.Calls.Part E₁ E₂ E₃ E₄))
    (H : List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N))
    (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _)
    (hI : List (Machines.Calls.Ev Ab (fictionet_core.layer.Either Ab₁ Ab₂)
      (fictionet_core.layer.Either Rq₁ Rq₂) (fictionet_core.layer.Either Ur₁ Ur₂)
      Rq Ur (fictionet_core.layer.Either Q₃ Q₄) (fictionet_core.layer.Either X₃ X₄) N))
    (Hp : _),
    Machines.Calls.Joined r₁ rd₁ r₂ rd₂ (Machines.Calls.bottoms g) h₁ (Machines.Calls.middles g) h₂ ∧
    Machines.Calls.JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num
      s.upper.upper.first_number s.upper.upper.second_number
      (Machines.Calls.middles g) h₂ (Machines.Calls.firsts g) h₃ (Machines.Calls.seconds g) h₄ Hp ∧
    Machines.Calls.belows H = Machines.Calls.belows h₁ ∧
    Machines.Calls.came H = Machines.Calls.came h₁ ∧
    Machines.Calls.downs H = Machines.Calls.downs h₁ ∧
    Machines.Calls.aboves H = Machines.Calls.aboves Hp ∧
    Machines.Calls.outs H = Machines.Calls.ups hI ∧
    Machines.Calls.outs hI = Machines.Calls.ups Hp ∧
    Machines.Calls.OnTimeAt r₁ (Machines.Calls.bottoms g) T ∧
    Machines.Calls.OnTimeAt r₂ (Machines.Calls.middles g) T ∧
    Machines.Calls.OnTimeAt r₃ (Machines.Calls.firsts g) T ∧
    Machines.Calls.OnTimeAt r₄ (Machines.Calls.seconds g) T

/-- `StackMeetsRfc` together with initial `Recoverable [] 0` on all four layers
implies `StackOnTime` on every `DrivenReach` run. -/
theorem stackOnTime_of_stackMeetsRfc
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    {num : fictionet_core.layer.Routed Ab'}
    {l₁ : fictionet_core.layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : fictionet_core.layer.Takes L₂ Ab Ab' Ur (fictionet_core.layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : fictionet_core.layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : fictionet_core.layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Machines.Calls.Api L Q A} {api₂ : Machines.Calls.Api L₂ Q₂ A₂}
    {a₃ : Machines.Calls.Api A₀ Q₃ X₃} {a₄ : Machines.Calls.Api B₀ Q₄ X₄}
    {r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Machines.Reading B₁ U₁ W₁ D₁ (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf)}
    {r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Machines.Reading B₂ U₂ W₂ D₂ (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur)}
    {r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Machines.Reading B₃ U₃ W₃ D₃ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf')}
    {r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Machines.Reading B₄ U₄ W₄ D₄ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB →
      List (Machines.Calls.Part E₁ E₂ E₃ E₄) →
      List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
    {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
    {s₀ s : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB}
    {T : Nat}
    (hm : Machines.Calls.StackMeetsRfc num l₁ l₂ u₁ u₂ api₁ api₂ a₃ a₄
      r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄)
    (hstart : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0)
    (fin₃ : r₃.Recoverable [] 0) (fin₄ : r₄.Recoverable [] 0)
    (run : Machines.Calls.DrivenReach (Machines.Calls.stackT num l₁ l₂ u₁ u₂)
      (Machines.Calls.stackApi a₃ a₄) (Machines.Calls.pairBackUp u₃ u₄)
      (Machines.Calls.pairSized sz₃ sz₄) s₀ T s) :
    StackOnTime num r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ s T := by
  obtain ⟨g, H, rel, o₁, o₂, o₃, o₄⟩ := hm.on_time hstart fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, _, _⟩ := hm.joined rel
  exact ⟨g, H, h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, o₁, o₂, o₃, o₄⟩

/-! ## 5. Concrete layer instances & RFC specifications of the `net` stack -/

abbrev netRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev netLinkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    LinkMem

def netLinkApi :
    Machines.Calls.Api ArrayLink
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer where
  call := fun s now q => fictionet_layer_link.Link.call LinkMem s now q
  admits := fun _ _ => True

def netLinkRfc (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (seed : U64) :=
  _root_.Link.Calls.rfc
    (_root_.Link.Calls.linkLayerConfig address seed
      (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
      fictionet_layer_link.nd.sample_from
      fictionet_layer_link.KEEP_MS
      fictionet_layer_link.nd.REACHABLE_TIME_MS)

/-- Exact signature of `LinkLayerNdBridge.link_meets_rfc` (definitionally equal). -/
abbrev LinkMeetsRfcProducer : Prop :=
  ∀ (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (seed : U64)
    (s₀ : ArrayLink),
    fictionet_layer_link.Link.new LinkMem config arenas medium address seed = ok (some s₀) →
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc netLinkTakes netLinkApi
        (netLinkRfc medium address seed)
        _root_.Link.Calls.linkReading
        _root_.Link.Calls.linkMaxFrame
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown

abbrev netIpTakes :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    IpMem

def netIpApi :
    Machines.Calls.Api ArrayIp (U32 × U32 × U8) (U32 × U32) where
  call := fun s now qy => do
    let x ← fictionet_layer_ip.Ip.max_sizes4 IpMem s now qy
    ok (x, s)
  admits := fun _ _ => True

def netIpRfc (mtu : Usize) :=
  let c := stackIpConfig mtu
  FictionetSpec.Ip.Host.Whole.whole
    (RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms
      [] [] [] [])
    RfcFormIpReading.ipHostChoices

abbrev netTcpTakes {M Bf Rn Rw Ow : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    tmem

def netTcpOpenApi {M Bf Rn Rw Ow : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :
    Machines.Calls.Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) where
  call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall tmem s now q
  admits := fun _ _ => True

abbrev netUdpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    umem

def netUdpApi {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Machines.Calls.Api (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) where
  call := fun s now qy => do
    let (x, s', out') ← fictionet_layer_udp.Udp.call umem s now qy.1 qy.2
    ok ((x, out'), s')
  admits := fun _ _ => True

unseal fictionet_layer_udp.memory.ADDRESSES in
noncomputable def netUdpRfc {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD) :=
  let ad := Udp.Host.readOr
    (umem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref uarenas.addresses)
    fictionet_layer_udp.memory.Addresses.NONE
  let s4 := Udp.Host.readOr (fictionet_layer_udp.source4_of uhost.source4 ad) uhost.source4
  Udp.Host.form fictionet_interface_datagrams.IcmpMessage
    (Udp.Host.udpLayerFacts s4 uhost.source6
      (@Std.Array.val U32 fictionet_layer_udp.memory.ADDRESSES ad.v4)
      (@Std.Array.val U128 fictionet_layer_udp.memory.ADDRESSES ad.v6)
      uhost.size4_max uhost.size6_max ucfg.payload_bytes uhost.ephemeral_seed
      (Udp.Host.udpSlotCount umem.fictionet_corelayerRowsSelf_RowsSocketInst uarenas.rows)
      fictionet_layer_udp.ephemeral_draw)

theorem stack_bounds_fit :
    _root_.Link.Calls.linkMaxFrame +
      (RfcFormIpReading.ipMaxPacketLen +
        max TcpProtoSpec.maxIpPayload Udp.maxLength) ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold _root_.Link.Calls.linkMaxFrame RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.maxIpPayload Udp.maxLength
  scalar_tac

theorem max_payload_le_usize_max_tcp : TcpProtoSpec.maxIpPayload ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold TcpProtoSpec.maxIpPayload
  scalar_tac

theorem max_payload_le_usize_max_udp : Udp.maxLength ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold Udp.maxLength
  scalar_tac

/-! ## 6. Initialization bundles & parameterized stack theorems -/

/-- Unconditional initialization hypotheses:
`Stack.new` constructs `st` (`link` + `ip`), `Udp.new` constructs `udp₀` over
lawful storage, and `tcp₀` is a clean closed-row TCP table over lawful storage
(matching `TcpLayerTop.tcp_meets_rfc`). Zero fixed MTU or buffer literals. -/
structure NetStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (seed : U64)
    (st : Stack)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (tn : Usize)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : Stack.new medium address mtu seed 0#u64 = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  mtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val
  tcp_owed_lawful : Machines.Storage.SliceLawful
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst
    tmem.coreconvertAsMutSelf_OwedSliceOwedInst
  tcp_rows_lawful : Machines.Storage.RowsLawful
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  tcp_owed_empty : tcp₀.owed_len = 0#usize
  tcp_owed_cap : ∀ places,
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref tcp₀.owed = ok places →
    tcp₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max
  tcp_reports_false : tcp₀.reports_owed = false
  tcp_deferred_zero : tcp₀.deferred_mask = 0#u8
  tcp_count : tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tcp₀.rows = ok tn
  tcp_closed : ∀ i row, i.val < tn.val →
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp₀.rows i = ok (some row) →
    row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- Parameterized whole-stack safety theorem (`net_meets_rfc_of_link`). -/
theorem net_meets_rfc_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {seed : U64} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu seed st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧ Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (Machines.Calls.Api.none _) (netUdpApi umem)
        (netLinkRfc medium address seed) _root_.Link.Calls.linkReading
        (netIpRfc mtu) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
        tcpReadingN
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        _root_.Link.Calls.linkMaxFrame RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => False) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSizedDown _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨⟨larenas, _, hlink_new⟩, hip_build, _⟩ :=
    stack_new_parts medium address mtu seed st hinit.mtu_lo hinit.mtu_hi hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address seed st.link hlink_new
  obtain ⟨Rel₂, start₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc IpMem
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (stackIpConfig mtu) stackIpLimits stackIpArenas
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      st.ip hip_build
  have m₂' : Machines.Calls.MeetsRfc netIpTakes netIpApi
      (netIpRfc mtu) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨Rel₃, start₃, m₃_raw⟩ :=
    TcpLayerTop.tcp_meets_rfc tmem cfgOf secret tolPpm tcfg tcp₀ tn
      (lawfulOwed_of_sliceLawful tmem hinit.tcp_owed_lawful)
      hinit.tcp_rows_lawful
      hinit.tcp_owed_empty hinit.tcp_owed_cap hinit.tcp_reports_false
      hinit.tcp_deferred_zero hinit.tcp_count hinit.tcp_closed
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp
    (fun rq octets o h => by
      cases o with
      | reply _ _ _ => exact h.2.2.2.1.symm
      | conn _ _ _ => cases h)
  obtain ⟨Rel₄, start₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpReading_unit_sized
  exact Machines.Calls.stack_meets_rfc
    m₁ m₂' m₃ m₄
    (fun s rq hd _ heq => IpLayerPads.pads_nothing IpMem s rq hd trivial heq)
    (fun s rq hd _ heq => TcpLayerTop.pads_nothing tmem s rq hd trivial heq)
    (fun _ rq _ _ _ => nomatch rq)
    routed_up_total
    stack_bounds_fit
    start₁ start₂ start₃ start₄

/-- Parameterized driven-run timeliness theorem (`net_on_time_of_link`). -/
theorem net_on_time_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {seed : U64} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu seed st tmem tcp₀ tn umem ucfg uhost uarenas udp₀)
    {T : Nat} {s}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (Machines.Calls.Api.none _) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => False) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackOf st tcp₀ udp₀) T s) :
    StackOnTime netRouted
      (netLinkRfc medium address seed) _root_.Link.Calls.linkReading
      (netIpRfc mtu) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
      tcpReadingN
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_of_link hlink cfgOf secret tolPpm tcfg hinit
  obtain ⟨Rel₄, start₄, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  exact stackOnTime_of_stackMeetsRfc hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (IpLayerTop.ip_recoverable_empty _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_recoverable_of_meetsRfc m₄ start₄)
    run

#print axioms net_meets_rfc_of_link
#print axioms net_on_time_of_link

/-! ## 7. Open-API initialization bundle & parameterized theorems -/

/-- Open-API initialization bundle connecting `Stack.new`, `key_of_seed`,
`Tcp.new` (with the inputs of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`), and `Udp.new`. -/
structure NetOpenStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (seed : U64)
    (st : Stack)
    (key : Std.Array U8 32#usize)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_BufferSliceU8Inst
      tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_RunsSliceRunInst
      tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful
      tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_OwedSliceOwedInst
      tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : Stack.new medium address mtu seed 0#u64 = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  mtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val
  tcp_key : fictionet_stack.key_of_seed seed = ok key
  tcp_new : fictionet_layer_tcp.Tcp.new tmem tcfg tarenas key = ok (some tcp₀)
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- Parameterized open-API whole-stack safety theorem (`net_meets_rfc_open_of_link`). -/
theorem net_meets_rfc_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (seed : U64) (st : Stack)
    (key : Std.Array U8 32#usize) (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu seed st key tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (netTcpOpenApi tmem) (netUdpApi umem)
        (netLinkRfc medium address seed) _root_.Link.Calls.linkReading
        (netIpRfc mtu) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        _root_.Link.Calls.linkMaxFrame RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSizedDown _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨⟨larenas, _, hlink_new⟩, hip_build, _⟩ :=
    stack_new_parts medium address mtu seed st hinit.mtu_lo hinit.mtu_hi hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address seed st.link hlink_new
  obtain ⟨Rel₂, start₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc IpMem
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (array_sliceLawful _ _) (array_sliceLawful _ _)
      (stackIpConfig mtu) stackIpLimits stackIpArenas
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      st.ip hip_build
  have m₂' : Machines.Calls.MeetsRfc netIpTakes netIpApi
      (netIpRfc mtu) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨Rel₃, start₃, m₃_raw, -⟩ :=
    TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged
      tmem tBuf tRuns tRows tOwed tcfg tarenas key tcp₀ hinit.tcp_new
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp tcpReading_unit_sized
  obtain ⟨Rel₄, start₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpReading_unit_sized
  exact Machines.Calls.stack_meets_rfc
    m₁ m₂' m₃ m₄
    (fun s rq hd _ heq => IpLayerPads.pads_nothing IpMem s rq hd trivial heq)
    (fun s rq hd _ heq => TcpLayerTop.pads_nothing tmem s rq hd trivial heq)
    (fun _ rq _ _ _ => nomatch rq)
    routed_up_total
    stack_bounds_fit
    start₁ start₂ start₃ start₄

/-- Parameterized open-API driven-run timeliness theorem (`net_on_time_open_of_link`). -/
theorem net_on_time_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (seed : U64) (st : Stack)
    (key : Std.Array U8 32#usize) (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu seed st key tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (netTcpOpenApi tmem) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackOf st tcp₀ udp₀) T s) :
    StackOnTime netRouted
      (netLinkRfc medium address seed) _root_.Link.Calls.linkReading
      (netIpRfc mtu) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_open_of_link hlink medium address mtu seed st key tmem tBuf tRuns tRows tOwed
      tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit
  obtain ⟨Rel₄, start₄, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  exact stackOnTime_of_stackMeetsRfc hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (IpLayerTop.ip_recoverable_empty _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_recoverable_of_meetsRfc m₄ start₄)
    run

#print axioms net_meets_rfc_open_of_link
#print axioms net_on_time_open_of_link

end NetTopCore

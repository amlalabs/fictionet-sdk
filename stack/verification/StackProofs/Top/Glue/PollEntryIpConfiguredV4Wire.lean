import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.V4Send

/-! Configured-IP owed-queue settling (`payload_max6_at_configured`,
`settle_owed_configured`) and static-route IPv4 ICMP builder
(`v4_send_configured`), factored independently of a full bundle and operating
directly on `IpConfiguredInv` with nonempty live `r4`/`r6`, retained
legacy IPv4 owed frames, and retained legacy IPv4 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section OwedSettling

variable {R MB : Usize}

private def v6FixedCfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- `Host.payload_max6` read at clock `T` under `IpConfiguredInv`. -/
theorem payload_max6_at_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (StackEffect.Tx.ipMem R MB) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨hlo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries, view, sameCount, records, bounds⟩ := hinv.pmtu
  let t := entries.val.take s.host.path_mtu_entries.2.val
  have size : t.length = q.pmtu6Slots := by
    simp [t, List.length_take, sameCount, Nat.min_eq_left view.fits]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds
    rw [sameCount]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  let t' := IpLayerPmtu.held6 T s.host.config.path_mtu_expiry_ms.2 t
  have size' : t'.length = q.pmtu6Slots := by simp [t', IpLayerPmtu.held6_length, size]
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths t' := by
    cases learned : s.host.has_pmtu6
    · have unlearned : ∀ e ∈ t, e.mtu.val = 0 := fun e he => by rw [view.empty learned e he]; rfl
      have h1 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (now := q.aged)
        (expiry := s.host.config.path_mtu_expiry_ms.2) t unlearned
      have h2 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (now := T)
        (expiry := s.host.config.path_mtu_expiry_ms.2) t unlearned
      rw [h2, ← h1]; simpa [t, sameCount] using records
    · simpa [t', t, sameCount, aged learned] using records
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.payload_max6_native (StackEffect.Tx.ipMem R MB)
    { s.host with now := T } entries view d
  refine ⟨r, hr, ?_⟩
  rw [IpLayerSend.sendLimit6_entry q size' width records' rfl]
  dsimp only at hrv ⊢
  have hslot := IpLayerPmtu.slotOf_natBytes q.pmtu6Slots d.val (by have := d.hmax; simpa using this)
  rw [hslot, sameCount, IpLayerPmtu.slot_held6]
  have hm2 := hinv.pmax.payload6; have floor := hinv.pmax.mtu6_floor
  change r.val = (if IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
    then min ((IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val)).mtu.val - 40)
      s.host.payload_max.2.val
    else s.host.payload_max.2.val) at hrv
  by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
  · have hin : d.val % s.host.path_mtu_entries.2.val < t.length := by
      by_contra hout
      have : IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val) = IpLayerPmtu.none6 := by
        unfold IpLayerPmtu.slot; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at holds; exact holds.1 rfl
    have bounds' : IpLayerPmtu.TableOk c.mtu.val t := by simpa [t, sameCount] using bounds
    have hbound := bounds' _ (IpLayerPmtu.slot_mem hin) holds.1
    simp only [holds, ↓reduceIte, holds.1] at hrv ⊢
    have hlo' := hinv.cfgOk.mtu_ge; split at hlo' <;> omega
  · simp only [holds, ↓reduceIte] at hrv ⊢
    simp only [show IpLayerPmtu.none6.mtu.val = 0 from rfl, ↓reduceIte]; omega

/-- Result of settling the owed queue on `IpConfiguredInv` (preserving all legacy
IPv4 owed frames and live IPv6 owed frames behind any dropped oversized IPv6 prefix). -/
structure SettleOwedConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat) where
  ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
  clock : U64
  state : Whole.State
  drops : List StackBoundary.Frame
  run : Host.settle_owed (StackEffect.Tx.ipMem R MB) s.host now =
    ok { s.host with icmp := ring, now := clock }
  owedEq : q.owed = drops ++ state.owed
  dropsOutgrown : ∀ f ∈ drops, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true
  stateEq : state = { q with owed := state.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) state
  ring_eq : ∃ (entries active : Slice Pmtu6)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
    (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
    icmp.Icmp.front_fitting (StackEffect.Tx.ipMem R MB) s.host.icmp active s.host.payload_max.2
      (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, ring)
  none_dropped : drops = [] → clock = s.host.now ∧ ring = s.host.icmp
  now_eq : drops ≠ [] → clock.val = max (min now.val (U64.max - 1)) s.host.now.val
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6
    { s with host := { s.host with icmp := ring, now := clock } } state

private theorem front_fitting_loop_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (t : Nat) (active : Slice Pmtu6) (nowArg expiryArg : U64) :
    ∀ (fs : List StackBoundary.Frame) (s : StackDriven.IpState R MB) (q : Whole.State),
      q.owed = fs → IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) →
      ∃ (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
        (ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
          (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
          (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
          (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
        (q' : Whole.State) (drops : List StackBoundary.Frame),
        icmp.Icmp.front_fitting_loop (StackEffect.Tx.ipMem R MB) s.host.icmp active
            s.host.payload_max.2 nowArg expiryArg =
          ok (o, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len) ∧
        q.owed = drops ++ q'.owed ∧
        (∀ f ∈ drops, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true) ∧
        q' = { q with owed := q'.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig t)) q' ∧
        IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } q' ∧
        ring.len.val + drops.length = s.host.icmp.len.val ∧
        (drops = [] → ring = s.host.icmp) := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv _
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.frames_len; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    exact ⟨none, s.host.icmp, q, [], by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte],
      rfl, (fun _ h => by cases h), rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
  | cons f rest ih =>
    intro s q hq hinv reads
    have howes : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp (f :: rest) := hq ▸ hinv.owed
    have hpos : s.host.icmp.len > 0#usize := by
      have := howes.frames_len; simp only [List.length_cons] at this; show 0 < s.host.icmp.len.val; omega
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedWire f (by rw [hq]; exact List.mem_cons_self)).1
    obtain ⟨first, hfirst, hfw⟩ := first_bytes_spec (StackEffect.Tx.ipMem R MB) s.host.icmp f rest howes
    have hfl : first.length = f.bytes.length := by rw [← hfw, wire_length]
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read v6FixedCfg first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    obtain ⟨o, hfront, _, _⟩ := front_spec (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed hinv.owed
    cases ofix with
    | none =>
      refine ⟨o, s.host.icmp, q, [], ?_, rfl, (fun _ h => by cases h), rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
      rw [icmp.Icmp.front_fitting_loop]; simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront]
    | some f6 =>
      obtain ⟨h40, hv6, _, _, _, _, hdst⟩ := hfix
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true :=
        decide_eq_true ⟨h40, hv6⟩
      obtain ⟨r, hr', hlow⟩ := reads f6.destination (source6 f.bytes) (trafficClass6 f.bytes)
      have hkey : (⟨true, source6 f.bytes, natBytes 16 f6.destination.val, trafficClass6 f.bytes⟩ : PathKey) =
          Whole.key6 f.bytes := by
        show _ = (⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩ : PathKey)
        rw [IpLayerV6.destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hlow
      have frameWithin : f.bytes.length ≤ 65535 := hflen.trans hinv.cfgOk.mtu_le
      have hr_le : r.val ≤ s.host.payload_max.2.val := by
        obtain ⟨r', hr'', v⟩ := IpLayerPmtu.path_payload6_spec active s.host.payload_max.2 f6.destination nowArg expiryArg
        rw [hr', Result.ok.injEq] at hr''; rw [hr'', v]; split_ifs <;> omega
      have hlink := hinv.pmax.payload6
      have hcast : (UScalar.cast .Usize r : Usize).val = r.val := U32.cast_Usize_val_eq r
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize) (by
        rw [hcast, show (40#usize : Usize).val = 40 from rfl]
        have bounded : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
        change 65575 ≤ Usize.max at bounded; omega))
      have hi3_val : i3.val = r.val + 40 := by rw [hi3v, hcast]; rfl
      have hbody : icmp.Icmp.front_fitting_loop (StackEffect.Tx.ipMem R MB) s.host.icmp active
            s.host.payload_max.2 nowArg expiryArg =
          (if Slice.len first <= i3 then do
             let o1 ← icmp.Icmp.front (StackEffect.Tx.ipMem R MB) s.host.icmp
             ok (o1, s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count, s.host.icmp.size,
               s.host.icmp.start, s.host.icmp.len)
           else do
             let self1 ← icmp.Icmp.pop (StackEffect.Tx.ipMem R MB) s.host.icmp
             icmp.Icmp.front_fitting_loop (StackEffect.Tx.ipMem R MB) self1 active
               s.host.payload_max.2 nowArg expiryArg) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hr', lift, hi3, decide_eq_true_eq]
      have hfits_iff : Slice.len first <= i3 ↔ f.bytes.length ≤ r.val + 40 := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor <;> (intro h; first | (have : (Slice.len first).val ≤ i3.val := h; omega) | (show (Slice.len first).val ≤ i3.val; omega))
      by_cases hfit : Slice.len first <= i3
      · refine ⟨o, s.host.icmp, q, [], ?_, rfl, (fun _ h => by cases h), rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
      · have hgt : min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        have hout : outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true := by
          unfold outgrown; rw [his6, Bool.true_and, decide_eq_true_eq]; exact hgt
        obtain ⟨q_icmp, hpopPost⟩ := pop_spec (StackEffect.Tx.ipMem R MB) s.host.icmp f rest howes
        let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          StepOutTooBigFacts.step (rest := rest) { owed_head := hq, is_ipv6 := his6, too_big := hgt, state_eq := rfl }
        have hinv1 := hinv.with_owed_sub hpopPost.owes hpopPost.count_eq hpopPost.size_eq
          (fun x hx => by rw [hq]; exact List.mem_cons_of_mem _ hx)
        obtain ⟨o', ring', q', drops', hloop, howed', hdrop', hst', hruns', hinv', hlen', _⟩ :=
          ih s1 q1 rfl hinv1 reads
        have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
          have h1 := hpopPost.owes.frames_len; have h2 := howes.frames_len
          simp only [List.length_cons] at h2; omega
        refine ⟨o', ring', q', f :: drops', ?_, by rw [hq, List.cons_append, ← howed'],
          (fun x hx => match List.mem_cons.mp hx with | Or.inl h => h ▸ hout | Or.inr hx => hdrop' x hx),
          by rw [hst'], runs_cons hstep hruns', hinv',
          (by dsimp only [s1] at hlen'; simp only [List.length_cons]; omega), fun h => nomatch h⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hpopPost.run, bind_ok]; exact hloop

/-- Native `Host.settle_owed` directly on `IpConfiguredInv` (nonempty `r4`/`r6`,
retained legacy IPv4 owed frames, zero `owedOk` requirement on IPv4 frames). -/
theorem settle_owed_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) (t : Nat) :
    Nonempty (SettleOwedConfiguredPost c e4 e6 r4 r6 g4 g6 s q now t) := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨active, read, _, _⟩ := IpLayerPmtu.owed_cache6_spec (StackEffect.Tx.ipMem R MB) s.host entries view
  let nowArg := core.cmp.impls.OrdU64.max now s.host.now
  let expiryArg := s.host.config.path_mtu_expiry_ms.2
  have reads : ∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
      path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
      min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40 := by
    intro d src tos
    have bound : q.aged < 2 ^ UScalarTy.U64.numBits := Nat.lt_of_le_of_lt hinv.agedLe s.host.now.hBounds
    let early : U64 := U64.ofNatCore q.aged bound
    have early_val : early.val = q.aged := U64.ofNatCore_val_eq bound
    obtain ⟨active', read', atNow, _⟩ := IpLayerPmtu.owed_cache6_spec (StackEffect.Tx.ipMem R MB)
      { s.host with now := early } entries view
    have same : active' = active := Result.ok_injective (read'.symm.trans read)
    subst active'
    obtain ⟨r1, h1, v1⟩ := payload_max6_at_configured hinv early (fun _ => early_val.symm) d src tos
    obtain ⟨r2, h2, _⟩ := IpLayerPmtu.path_payload6_spec active s.host.payload_max.2 d nowArg expiryArg
    have hle : early.val ≤ nowArg.val := by
      rw [early_val]; change q.aged ≤ (core.cmp.impls.OrdU64.max now s.host.now).val
      rw [core.cmp.impls.OrdU64.max_val]; exact Nat.le_trans hinv.agedLe (Nat.le_max_right _ _)
    have mono := IpLayerPmtu.path_payload6_mono active s.host.payload_max.2 d hle ((atNow d).trans h1) h2
    exact ⟨r2, h2, by omega⟩
  obtain ⟨o, i', q', drops, hloop, howed, hdrop, hst, hruns, hinv', hlen, hsame⟩ :=
    front_fitting_loop_configured t active nowArg expiryArg q.owed s q rfl hinv reads
  have hff : icmp.Icmp.front_fitting (StackEffect.Tx.ipMem R MB) s.host.icmp active
      s.host.payload_max.2 (nowArg, expiryArg) = ok (o, i') := by
    unfold icmp.Icmp.front_fitting; simp only [Std.uncurry_apply_pair]; rw [hloop, bind_ok]; rfl
  have hring : ∃ (entries active : Slice Pmtu6)
      (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
      icmp.Icmp.front_fitting (StackEffect.Tx.ipMem R MB) s.host.icmp active s.host.payload_max.2
        (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, i') :=
    ⟨entries, active, o, view.read, read, hff⟩
  have hbody : Host.settle_owed (StackEffect.Tx.ipMem R MB) s.host now =
      (if i'.len != s.host.icmp.len then do
         let (_, self1) ← Host.tick (StackEffect.Tx.ipMem R MB) { s.host with icmp := i' } now
         ok self1
       else ok { s.host with icmp := i' }) := by
    rcases cap : s.host.path_mtu_entries with ⟨count4, count6⟩
    rcases sizes : s.host.payload_max with ⟨v4, v6⟩
    rcases exp : s.host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    have hexp : expiryArg = exp6 := by simp [expiryArg, exp]
    simp only [sizes, hexp] at hff
    have read' := read
    have hentries : s.host.pmtu6.to_slice = entries := Result.ok_injective view.read
    cases learned : s.host.has_pmtu6 <;>
      simp only [learned, Bool.false_eq_true, ↓reduceIte, cap, Slice.index_SliceIndexRangeToUsizeSliceInst] at read' <;>
      simp [Host.settle_owed, cap, sizes, exp, learned, hentries, read', lift,
        show core.cmp.impls.OrdU64.max now s.host.now = nowArg from rfl, hff]
  by_cases hd : drops = []
  · have hlenEq : i'.len = s.host.icmp.len := congrArg icmp.Icmp.len (hsame hd)
    exact ⟨⟨i', s.host.now, q', drops, by rw [hbody, hlenEq]; simp, howed, hdrop, hst, hruns, hring,
      fun _ => ⟨rfl, hsame hd⟩, fun h => absurd hd h, hinv'⟩⟩
  · have hne : (i'.len != s.host.icmp.len) = true := by
      have hl : drops.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
      simp only [bne_iff_ne, ne_eq]; intro he; rw [he] at hlen; omega
    obtain ⟨eff, h1, htickPost⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) { s.host with icmp := i' } now
    have hh1 := htickPost.host_eq; subst hh1
    have heff' : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [htickPost.eff_val]; exact Nat.max_comm _ _
    have hge : s.host.now.val ≤ eff.val := by rw [heff']; exact Nat.le_max_right _ _
    exact ⟨⟨i', eff, q', drops, by rw [hbody, hne]; simp only [↓reduceIte]; rw [htickPost.run, bind_ok]; rfl,
      howed, hdrop, hst, hruns, hring, fun h => absurd h hd, fun _ => heff',
      hinv'.with_now eff hge (by have := hinv.nowBelowMax; omega)⟩⟩

end OwedSettling

section V4SendStatic

variable {R MB : Usize}

/-- Queued IPv4 ICMP frame produced by `v4.send` on `IpConfiguredInv` with live `r4`. -/
structure V4SendConfiguredQueued
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (data : Slice U8) (x : Icmp4Message)
    (h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (nh : U32) (f : StackBoundary.Frame) (dg : Ipv4Datagram) : Prop where
  len_le_mtu : 28 + data.length ≤ c.mtu.val
  hop : FirstHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 nh
  nextHop_eq : f.nextHop = natBytes 4 nh.val
  carries : Carries4 dg f
  whole : Ipv4Whole dg
  ihl : dg.header.ihl.toNat = 5
  total_length : dg.header.totalLength.toNat = 28 + data.length
  tos : dg.header.tos = 0
  id : dg.header.identification = 0
  df : dg.header.df = true
  mf : dg.header.mf = false
  offset : dg.header.fragmentOffset = 0
  ttl : dg.header.ttl.toNat = c.hop_limit.val
  protocol : dg.header.protocol.toNat = 1
  src : dg.header.src.toNat = from_.val
  dst : dg.header.dst.toNat = to_.val
  options : dg.header.options = []
  encodes : Icmp4Encodes x dg.payload
  frame_len : f.bytes.length = 28 + data.length
  frame_tos : f.tos = 0
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ [f] }

/-- Full postcondition of native `v4.send` on `IpConfiguredInv` with nonempty live `r4`. -/
structure V4SendConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)) : Prop where
  run : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data = ok h'
  same_non_icmp : h' = { s.host with icmp := h'.icmp }
  outcome :
    (((c.mtu.val < 28 + data.length ∧ h' = s.host) ∨
      (NoHop4Static c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 ∧
        Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ to_ 0#u8 = ok none ∧ h' = s.host) ∨
      s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    ∃ nh f dg, V4SendConfiguredQueued c e4 e6 r4 r6 g4 g6 s q from_ to_ data x h' nh f dg

private theorem listn_toList_inj {n : Nat} {x y : Data.ListN.ListN U8 n}
    (h : x.toList = y.toList) : x = y := by
  induction x with
  | nil => cases y; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rw [h.1, ih h.2]

private theorem listn_toList_len {n : Nat} (x : Data.ListN.ListN U8 n) : x.toList.length = n := by
  induction x with | nil => rfl | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]

/-- Native `v4.send` directly on `IpConfiguredInv` with nonempty live static routes `r4`:
builds an atomic (`DF=1, ID=0`) ICMPv4 message, routes via `FirstHop4Static`, and
preserves all retained legacy IPv4 and live IPv6 owed frames. -/
theorem v4_send_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h', V4SendConfiguredPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg data x h' := by
  have hcfg : s.host.config = c := hinv.cfgEq
  obtain ⟨_, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (show 20#usize + 8#usize ⦃ y => y.val = 28 ⦄ by step as ⟨y, hy⟩; exact hy)
    rw [hy]; congr 1; exact UScalar.eq_of_val_eq hyv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ y => y.val = 28 + data.length ⦄ by
      step as ⟨y, hy⟩; rw [hy]; simp [Slice.len, Slice.length])
  have hv4_send_let : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data = (do
      let i ← v4.HEADER + 8#usize
      let i1 := Slice.len data
      let length ← i + i1
      if length > s.host.config.mtu then ok s.host
      else
        let o ← Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ to_ 0#u8
        match o with
        | none => ok s.host
        | some hop =>
          let (o1, slot_back) ← icmp.Icmp.slot (StackEffect.Tx.ipMem R MB) s.host.icmp
          match o1 with
          | none => let i2 := slot_back none; ok { s.host with icmp := i2 }
          | some place =>
            let i2 := Slice.len place
            if length > i2 then let i3 := slot_back o1; ok { s.host with icmp := i3 }
            else
              let (out, index_mut_back) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) place { «end» := length }
              let (s0, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out { start := i }
              let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 data
              let out1 := index_mut_back1 s1
              let (s2, index_mut_back2) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1 { start := v4.HEADER }
              let (r, s3) ← fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2
              let (b, s4) ←
                match r with
                | core.result.Result.Ok i3 => do
                  let b1 ← match i3.val with | 8 => ok true | _ => ok false
                  ok (b1, s3)
                | core.result.Result.Err _ => ok (false, s3)
              if b then
                let out2 := index_mut_back2 s4
                let (s5, index_mut_back3) ←
                  core.slice.index.Slice.index_mut
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out2 { start := v4.HEADER }
                let (_, s6) ← fictionet_proto_ip.icmp.seal4 s5
                let out3 := index_mut_back3 s6
                let (b1, out4) ←
                  fictionet_proto_ip.ipv4.write out3
                    { tos := 0#u8, identification := 0#u16, dont_fragment := true,
                      ttl := s.host.config.hop_limit, protocol := v4.ICMP,
                      source := from_, destination := to_ }
                if b1 then
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  let i4 ← icmp.Icmp.push (StackEffect.Tx.ipMem R MB) i3 length hop
                  ok { s.host with icmp := i4 }
                else
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  ok { s.host with icmp := i3 }
              else
                let out2 := index_mut_back2 s4
                let place1 := index_mut_back out2
                let i3 := slot_back (some place1)
                ok { s.host with icmp := i3 }) := rfl
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, ?_, rfl, Or.inl ⟨Or.inl ⟨hbig, rfl⟩, hinv⟩⟩
    rw [hv4_send_let, hstep_len, bind_ok]; dsimp only; rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte]
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSizeMtu
    obtain ⟨sg, hlpm, hhop⟩ := ipConfiguredInv_next_hop4_for hinv from_ to_ 0#u8
    cases hcase : hop4WithStatic c e4 (redirOf s.host) sg from_ to_ 0#u8 with
    | none =>
      rw [hcase, Option.map_none] at hhop
      refine ⟨s.host, ?_, rfl, Or.inl ⟨Or.inr (Or.inl ⟨⟨sg, hlpm, hcase⟩, hhop, rfl⟩), hinv⟩⟩
      rw [hv4_send_let, hstep_len, bind_ok]; dsimp only; rw [hadd_len, bind_ok]
      simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok]
    | some nh =>
      rw [hcase, Option.map_some] at hhop
      by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ :=
          slot_full (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
        let h' := { s.host with icmp := back none }
        have hinv' : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q :=
          hinv.with_owed_sub (by simpa [h', hback_eq] using hinv.owed)
            (by simp [hback_eq]) (by simp [hback_eq]) (fun _ hf => hf)
        refine ⟨h', ?_, rfl, Or.inl ⟨Or.inr (Or.inr hfull), hinv'⟩⟩
        rw [hv4_send_let, hstep_len, bind_ok]; dsimp only; rw [hadd_len, bind_ok]
        simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok, hslot]; rfl
      · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by have := hinv.owed.len_le; omega
        obtain ⟨place, back, hslotPost⟩ :=
          slot_push (StackEffect.Tx.ipMem R MB) hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_c
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by
            simpa [Slice.len, Slice.length] using hslotPost.slot_length
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hslotPost.slot_length]; simpa [hlenU_val] using hfit_sz
        obtain ⟨out0, back0, hidx0, hwin_out0⟩ := slice_to_mut_ok place { «end» := lenU } (by dsimp only; exact hlen_le_pl)
        have hout0_len : out0.length = 28 + data.length := by simpa [hlenU_val] using hwin_out0.length_eq
        obtain ⟨s_d, back1, hidx1, hwin_s_d⟩ := slice_from_mut_ok out0 { start := 28#usize } (by
          change 28 ≤ out0.length; rw [hout0_len]; omega)
        have hsd_eq_d : s_d.length = data.length := by
          have := hwin_s_d.length_eq; dsimp only at this; rw [hout0_len] at this; change s_d.length = 28 + data.length - 28 at this; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by simp [out1, hwin_s_d.back_eq, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hwin_s_d.back_eq, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by simpa [Slice.length] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨s2, back2, hidx2, hwin_s2⟩ := slice_from_mut_ok out1 { start := 20#usize } (by
          change 20 ≤ out1.length; rw [hout1_len]; omega)
        have hs2_len_eq : s2.length = 8 + data.length := by
          have := hwin_s2.length_eq; dsimp only at this; rw [hout1_len] at this; change s2.length = 28 + data.length - 20 at this; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by rw [hwin_s2.val_eq, List.drop_drop]; simpa using hout1_drop28
        have hwf_msg : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
            | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
                let q0 := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                q0.length ≥ 20 ∧ v4Version q0 = 4 ∧ v4Ihl q0 ≥ 5 ∧ q0.length ≥ v4HeaderLen q0
            | .V4ParameterProblem c0 p0 =>
                let q0 := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                (q0.length ≥ 20 ∧ v4Version q0 = 4 ∧ v4Ihl q0 ≥ 5 ∧ q0.length ≥ v4HeaderLen q0) ∨
                (c0.val = 0 ∧ p0.val = 0 ∧ V4BadIhlReportable q0)
            | .V4TimestampRequest _ | .V4TimestampReply _ => s2.length = 20
            | .V4InformationRequest _ | .V4InformationReply _ => s2.length = 8
            | _ => True := by
          have hq_eq : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg <;> simp only [hq_eq] at hmsg_ok hquote_ok ⊢ <;> trivial
        obtain ⟨⟨r_w, s3⟩, hw_icmp, _⟩ := ok_of_spec (IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s2)
        have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
          cases r_w with
          | Ok nw =>
            obtain ⟨_, _, _, hwr⟩ := IcmpWrite.written _ s2 hw_icmp
            refine ⟨nw, rfl, ?_, hwr.length_eq⟩
            cases msg with
            | V4EchoReply _ => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields
            | V4DestinationUnreachable _ mtu =>
              cases mtu with
              | Unused => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields
              | Mtu _ => simp at hmsg_ok
            | V4TimeExceeded _ => simpa [IcmpWrite.fieldsOf, Wire.beBytes] using hwr.length_eq_fields
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable _ mtu => cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | V4TimeExceeded _ => exact hmsg_ok.1
              | _ => simp at hmsg_ok)
            rw [ho'] at hw_icmp
            exact absurd (Prod.mk.inj (Result.ok_injective hw_icmp)).1 (fun h => by cases h)
        obtain ⟨nw, rfl, hnw8, hlen3_s2⟩ := hr_w_ok
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨ok_s, s6, hseal, _⟩ := IcmpChecksum.sealed4 s3
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨_, hlen6, _, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hwin_s2.back_eq, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨s5, back3, hidx3, hwin_s5⟩ := slice_from_mut_ok out2 { start := 20#usize } (by
          change 20 ≤ out2.length; rw [hout2_len]; omega)
        have hs5_is_s3 : s5 = s3 := by
          have hs5_v : s5.val = s3.val := by
            have hs5_eq : s5.val = out2.val.drop 20 := by simpa using hwin_s5.val_eq
            rw [hs5_eq, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hwin_s2.back_eq]]
            have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
            have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
            rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
          cases s5 with | mk l5 a5 _ =>
          cases s3 with | mk l3 a3 _ =>
          have hl : l5 = l3 := by rw [← listn_toList_len a5, ← listn_toList_len a3]; exact congrArg List.length hs5_v
          subst hl; have ha : a5 = a3 := listn_toList_inj hs5_v; subst ha; rfl
        rw [← hs5_is_s3] at hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hwin_s5.back_eq, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hwin_s5.back_eq]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨out4, dg, hw4, hwr4⟩ := Ipv4Write.header_written out3 og4 (by omega) (by omega)
        have hx_eq : Icmp4Encodes x dg.payload := by
          rw [hwr4.payload_eq, ← wire_eq, ← wire_drop, hout3_drop20]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply _ => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable _ mtu =>
            cases mtu with
            | Unused => obtain ⟨_, rfl⟩ := hmsg_ok; simpa [wire, hd8, hbv8] using henc_i
            | Mtu _ => simp at hmsg_ok
          | V4TimeExceeded _ => obtain ⟨_, rfl⟩ := hmsg_ok; simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at hmsg_ok
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hwin_out0.back_eq, List.length_setSlice!]
          simpa [Slice.length, hslotPost.slot_length] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hwin_out0.back_eq]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hwr4.length_eq.trans hout3_len
          unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hlen_le_pl]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hslotPost.write_back place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, hplace1_take]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hwr4.length_eq.trans hout3_len
        have hinv' := hinv.with_owed_push4 howes' hcnt_eq' hsz_eq' ⟨by omega, rfl⟩ (by simp [f, length_natBytes])
        have hsend_eq : v4.send (StackEffect.Tx.ipMem R MB) s.host (from_, to_) msg data =
            ok { s.host with icmp := icmp' } := by
          have sb : ∀ {α β : Type} {x : Result α} {a : α} {fn : α → Result β} {r : Result β},
              x = ok a → fn a = r → (do let y ← x; fn y) = r := fun hx hf => by rw [hx, bind_ok, hf]
          rw [hv4_send_let]
          refine sb hstep_len ?_; refine sb hadd_len ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
          refine sb hhop ?_; refine sb hslotPost.run ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
          refine sb hidx0 ?_; refine sb hidx1 ?_; refine sb hcopy ?_
          refine sb (by rw [hhdr4]; exact hidx2) ?_; refine sb hw_icmp ?_
          refine sb (a := (true, s3)) (by
              change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
              rw [hnw8]; exact bind_ok true _) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine sb (by rw [hhdr4]; exact hidx3) ?_; refine sb hseal ?_
          refine sb (by simpa [og4, hcfg, v4.ICMP] using hw4) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          exact sb hpush rfl
        refine ⟨{ s.host with icmp := icmp' }, hsend_eq, rfl, Or.inr ⟨nh, f, dg, {
          len_le_mtu := hle_mtu, hop := ⟨sg, hlpm, hcase⟩, nextHop_eq := rfl
          carries := ⟨hwr4.encodes, by dsimp only [f]; rw [hwr4.tos_eq]; rfl⟩
          whole := ⟨hwr4.offset_zero, hwr4.mf_clear⟩
          ihl := hwr4.ihl_eq, total_length := hwr4.total_length_eq.trans hout3_len
          tos := BitVec.eq_of_toNat_eq hwr4.tos_eq
          id := BitVec.eq_of_toNat_eq hwr4.identification_eq, df := hwr4.df_eq
          mf := hwr4.mf_clear, offset := BitVec.eq_of_toNat_eq hwr4.offset_zero, ttl := hwr4.ttl_eq
          protocol := hwr4.protocol_eq, src := hwr4.src_eq, dst := hwr4.dst_eq
          options := hwr4.options_nil, encodes := hx_eq, frame_len := hf_len
          frame_tos := rfl, inv := hinv' }⟩⟩

end V4SendStatic

#print axioms payload_max6_at_configured
#print axioms settle_owed_configured
#print axioms v4_send_configured

end StackGlue.Poll

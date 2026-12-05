import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Takes

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `header_now_device_refused_spec`, `header_v4_now_le_mtu`, `pad_map_ofWire`, `request_header_busy_of_resolve4`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "macOf!" a:term:max : term =>
  `(Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (($a).val.getD i.val 0#u8))

local macro "bytes4!" a:term:max : term =>
  `((Wire.beBytes 4 ($a).val).map _root_.Link.ofWire)

local macro "bytes16!" a:term:max : term =>
  `((Wire.beBytes 16 ($a).val).map _root_.Link.ofWire)

local macro "readSendRefusal!" f:term:max : term =>
  `(match ($f : fictionet_interface_datagrams.SendRefusal) with
    | .Arguments => StackBoundary.SendRefusal.arguments
    | .NoRoute => StackBoundary.SendRefusal.noRoute
    | .TooLarge => StackBoundary.SendRefusal.tooLarge
    | .LocalNetwork => StackBoundary.SendRefusal.localNetwork)

local macro "readAddress!" a:term:max : term =>
  `(match ($a : fictionet_core.addresses.Address) with
    | .V4 b => b.val.map _root_.Link.ofWire
    | .V6 b => b.val.map _root_.Link.ofWire)

local macro "readAddressReport!" r:term:max : term =>
  `(match ($r : fictionet_interface_packets.AddressReport) with
    | .Assigned a => StackBoundary.AddressReport.assigned (bytes16! a)
    | .Duplicate a d => StackBoundary.AddressReport.duplicate (bytes16! a) d
    | .Preferred a => StackBoundary.AddressReport.preferred (bytes16! a)
    | .Deprecated a => StackBoundary.AddressReport.deprecated (bytes16! a)
    | .Invalid a => StackBoundary.AddressReport.invalid (bytes16! a))

local macro "readParameters!" p:term:max : term =>
  `(StackBoundary.LinkParameters.mk ($p).link_mtu.val ($p).cur_hop_limit.val)

local macro "linkReading!" : term =>
  `(Machines.Reading.mk
      (B := _root_.Link.Calls.Below) (U := _root_.Link.Calls.Up)
      (W := _root_.Link.Calls.Above) (D := _root_.Link.Calls.Down)
      (B' := Machines.Calls.Took (fictionet_interface_frames.Wire (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_datagrams.SendRefusal)
      (U' := Machines.Calls.Told (fictionet_interface_packets.ToIp (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
      (W' := Machines.Calls.Asked (fictionet_interface_packets.Frame Aeneas.Std.U32)
        fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (D' := Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device)
      (fun _ t => match t with
        | .record w => _root_.Link.Calls.Below.frame (w.bytes.val.map _root_.Link.ofWire)
        | .never f => _root_.Link.Calls.Below.deviceRefused (readSendRefusal! f))
      (fun _ a => match a with
        | .unit rq body =>
            _root_.Link.Calls.Above.send
              ⟨readAddress! rq.next_hop, body.map _root_.Link.ofWire, rq.tos.val⟩
        | .request rq =>
            _root_.Link.Calls.Above.sendRequest (readAddress! rq.next_hop) rq.bytes.val
        | .refusal _ => _root_.Link.Calls.Above.taken
        | .call q => match q with
          | .Address4 (.Install addr) =>
              _root_.Link.Calls.Above.address4 (.install (bytes4! addr))
          | .Address4 (.Withdraw addr) =>
              _root_.Link.Calls.Above.address4 (.withdraw (bytes4! addr))
          | .Address (.Install addr anyc pref val) =>
              _root_.Link.Calls.Above.request
                (.install (bytes16! addr) anyc (pref.map (·.val)) (val.map (·.val)))
          | .Address (.Withdraw addr) =>
              _root_.Link.Calls.Above.request (.withdraw (bytes16! addr))
          | .Confirm cf =>
              _root_.Link.Calls.Above.confirm ⟨bytes16! cf.neighbor⟩
          | .Report addr =>
              _root_.Link.Calls.Above.queryReport (bytes16! addr)
          | .Parameters =>
              _root_.Link.Calls.Above.queryParameters)
      (fun t u => match t with
        | .record x => u = match x with
          | .Packet (.Ipv4 b cst) =>
              _root_.Link.Calls.Up.ip (.ipv4 (b.val.map _root_.Link.ofWire)
                (match cst with
                  | .Unicast => StackBoundary.LinkCast.unicast
                  | .Multicast => StackBoundary.LinkCast.multicast
                  | .Broadcast => StackBoundary.LinkCast.broadcast))
          | .Packet (.Ipv6 b m) =>
              _root_.Link.Calls.Up.ip (.ipv6 (b.val.map _root_.Link.ofWire) m)
          | .Packet (.Failure fl) =>
              _root_.Link.Calls.Up.ip (.failure
                { ipv6 := match fl.destination with | .V4 _ => false | .V6 _ => true
                  source := readAddress! fl.source
                  destination := readAddress! fl.destination
                  tos := fl.tos.val
                  nextHop := readAddress! fl.next_hop })
          | .Address r => _root_.Link.Calls.Up.report (readAddressReport! r)
          | .Parameters p => _root_.Link.Calls.Up.parameters (readParameters! p)
          | .Unreachable un => _root_.Link.Calls.Up.unreachable (readAddress! un.next_hop)
        | .answer a => u = match a with
          | .Done => _root_.Link.Calls.Up.answerDone
          | .Reported r => _root_.Link.Calls.Up.answerReport (some (readAddressReport! r))
          | .Unreported => _root_.Link.Calls.Up.answerReport none
          | .Parameters p => _root_.Link.Calls.Up.answerParameters (readParameters! p)
        | .never f => u = _root_.Link.Calls.Up.sendRefused (readSendRefusal! f))
      (fun d o => match d with
        | .unit _ body => o = _root_.Link.Calls.Down.frame (body.map _root_.Link.ofWire)
        | .request _ => o = _root_.Link.Calls.Down.deviceRequest
        | .refusal _ => False)
      none)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

local macro "linkCfg!" address:term:max individual:term:max reachable:term:max : term =>
  `(_root_.Link.Calls.Config.mk
      { st := ⟨_root_.Link.Arp.hrdEthernet, ($address).val.map _root_.Link.ofWire, []⟩
        recog := ⟨macOf! ($address), ($individual), _root_.Link.Eth.isGroup, fun _ g => g, false⟩
        timeout := fictionet_layer_link.KEEP_MS.val
        flushes := ⟨by simp, by simp [fictionet_layer_link.KEEP_MS]⟩ }
      ⟨1500, 0, 30000, ($reachable), 1000⟩
      1
      false
      600
      198
      1000
      false
      (some 4)
      (some 4)
      (some 16)
      (some 32)
      false)

local macro "validCfg!" config:term:max : term =>
  `(($config).addresses.val ≤ 4 ∧ ($config).neighbours.val ≤ 8 ∧ ($config).addresses6.val ≤ 4 ∧
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).owed.val ≤ 8)

theorem bind_pair_ok_elim {α₁ α₂ β : Type} {m : Result (α₁ × α₂)} {f : α₁ → α₂ → Result β} {y : β}
    (h : (do let (a, b) ← m; f a b) = ok y) : ∃ a b, m = ok (a, b) ∧ f a b = ok y := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_elim h
  exact ⟨a, b, hm, hf⟩

theorem emit_dad_burst_lt {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize) (out out' : Slice U8)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hemit : discovery.Link.emit_dad Mem s s.now idx out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  have hsent0 : o.dad.sent = 0#u32 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent
    have h0v : (0#u32).val = 0 := rfl
    exact UScalar.eq_of_val_eq (by omega)
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
  unfold discovery.Link.emit_dad at hemit
  simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨dl, -, hemit⟩ := bind_ok_elim hemit
  simp only [mem_own_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hemit
  obtain ⟨⟨tested, back1⟩, hmut, htv, hbv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; exact hidx4))
  rw [hmut, Std.bind_ok] at hemit
  simp only [uncurry_apply_pair] at hemit
  have hteq : tested = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1; simp only [Array.val_to_slice] at htv; rw [htv]; exact (Option.some.inj h1).symm
  obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
    (U32.add_spec (x := tested.dad.sent) (y := 1#u32) (by rw [hteq, hsent0]; scalar_tac))
  rw [hi1, Std.bind_ok] at hemit
  obtain ⟨due', -, hemit⟩ := bind_ok_elim hemit
  rw [ok.injEq, Prod.mk.injEq] at hemit
  obtain ⟨hs'_eq, -⟩ := hemit
  let o' : nd.Own :=
    { tested with dad := { tested.dad with sent := i1 }, deadline := dl, last := s.now, refused := .Never }
  have hown'_val : s'.nd.own.val = s.nd.own.val.set idx.val o' := by
    rw [← hs'_eq]; dsimp only
    have hb : (back1 o').val = s.nd.own.val.set idx.val o' := by
      rw [show back1 o' = s.nd.own.to_slice.set idx o' from congrFun hbv o', slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
  have htake'_eq : s'.nd.own.val.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    rw [hown'_val, List.take_set]
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; have := inv.own_len_le; omega
  have hget_take : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
    rw [List.getElem_take]
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1; exact (Option.some.inj h1).symm
  have htent_eq : (s'.nd.own.val.take s'.nd.own_len.val).countP
        (fun x : nd.Own => match x.state with | .Tentative => true | _ => false) =
      (s.nd.own.val.take s.nd.own_len.val).countP
        (fun x : nd.Own => match x.state with | .Tentative => true | _ => false) := by
    have hlen_eq : s'.nd.own_len = s.nd.own_len := by rw [← hs'_eq]
    rw [hlen_eq, htake'_eq]
    have hc := countP_set_local (fun x : nd.Own => match x.state with | .Tentative => true | _ => false)
      (s.nd.own.val.take s.nd.own_len.val) idx.val o' (by omega)
    rw [hget_take] at hc
    have ho'_st : o'.state = .Tentative := by dsimp only [o']; rw [hteq]; exact hst
    simp only [hst, ho'_st, ↓reduceIte] at hc; omega
  have hdu_lt : LinkLayerWakeProgress.dadUnsentCount s' < LinkLayerWakeProgress.dadUnsentCount s := by
    unfold LinkLayerWakeProgress.dadUnsentCount
    have hlen_eq : s'.nd.own_len = s.nd.own_len := by rw [← hs'_eq]
    rw [hlen_eq, htake'_eq]
    let p : nd.Own → Bool := fun o => match o.state with | .Tentative => o.dad.sent == 0#u32 | _ => false
    change ((s.nd.own.val.take s.nd.own_len.val).set idx.val o').countP p <
      (s.nd.own.val.take s.nd.own_len.val).countP p
    have hc := countP_set_local p (s.nd.own.val.take s.nd.own_len.val) idx.val o' (by omega)
    rw [hget_take] at hc
    have ho'_st : o'.state = .Tentative := by dsimp only [o']; rw [hteq]; exact hst
    have ho'_sent : o'.dad.sent = i1 := rfl
    have hi1_ne0 : (i1 == 0#u32) = false := by
      have : i1.val = 1 := by rw [hteq, hsent0] at hi1v; simpa using hi1v
      exact beq_false_of_ne (fun h => by rw [h] at this; simp at this)
    have hpo : p o = true := by dsimp only [p]; simp [hst, hsent0]
    have hpo' : p o' = false := by dsimp only [p]; simp [ho'_st, ho'_sent, hi1_ne0]
    rw [hpo, hpo'] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    omega
  have hcore_eq : LinkLayerWakeProgress.coreWakeRank s' = LinkLayerWakeProgress.coreWakeRank s := by
    unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount LinkLayerWakeProgress.knownNdCount
    have hf : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
        s'.nd.cache = s.nd.cache ∧ s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧
        s'.owed_len = s.owed_len := by rw [← hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    have ht1 : ∀ l : List nd.Own, l.countP (fun x : nd.Own => match x.state with | .Tentative => true | _ => false) =
        l.countP (fun x : nd.Own => match x.state with | .Tentative => true | _ => false) := fun _ => rfl
    have hcnt_same : (s'.nd.own.val.take s'.nd.own_len.val).countP LinkLayerWakeProgress.isTentative =
        (s.nd.own.val.take s.nd.own_len.val).countP LinkLayerWakeProgress.isTentative := htent_eq
    omega
  have hrest_eq : s'.owed_len = s.owed_len ∧ LinkLayerWakeProgress.rsBurst s' = LinkLayerWakeProgress.rsBurst s ∧
      LinkLayerWakeProgress.arpBurst s' = LinkLayerWakeProgress.arpBurst s := by
    unfold LinkLayerWakeProgress.rsBurst LinkLayerWakeProgress.arpBurst
    rw [← hs'_eq]; exact ⟨rfl, rfl, rfl⟩
  unfold LinkLayerWakeProgress.linkBurst
  rw [hcore_eq, hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2]; omega

theorem emit_ns_burst_lt {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize) (out out' : Slice U8)
    (hplace : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hready : LinkLayerNdWire.nsReadyPred s s.now n)
    (hemit : discovery.Link.emit_ns Mem s s.now place out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  obtain ⟨hn_nz, hn_want, -⟩ := hready
  have hlive : n.failed = false := by
    cases hfailed : n.failed with
    | false => rfl
    | true => exact (hn_want (inv.cache_failed n hn_mem hn_nz hfailed).2.1).elim
  have hcf := inv.cache_fields n hn_mem hn_nz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hcf.2.2.2.2.2.2.1 hn_want
  unfold discovery.Link.emit_ns at hemit
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨⟨_, _, _⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨⟨_, dl⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair, mem_cache_mut, array_as_mut_eq, Std.bind_ok] at hemit
  obtain ⟨⟨en0, back1⟩, hmut, henv, hbv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hplace))
  rw [hmut, Std.bind_ok] at hemit
  simp only [uncurry_apply_pair] at hemit
  have heneq : en0 = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1; simp only [Array.val_to_slice] at henv; rw [henv]; exact (Option.some.inj h1).symm
  simp only [lift, Std.bind_ok] at hemit
  obtain ⟨due', -, hemit⟩ := bind_ok_elim hemit
  rw [ok.injEq, Prod.mk.injEq] at hemit
  obtain ⟨hs'_eq, -⟩ := hemit
  let i1 : U8 := core.num.U8.saturating_add en0.sent 1#u8
  have hi1_val : i1.val = n.sent.val + 1 := by
    dsimp only [i1]; rw [heneq, LinkLayerNdWire.u8_saturating_add_val]
    have h1v : (1#u8).val = 1 := rfl
    have := hsent_lt3; omega
  let n' : nd.Neighbour6 := { en0 with since := s.now, deadline := dl, sent := i1, want_ns := .Nothing, ns_spaced_from := .At s.now }
  have hcache'_val : s'.nd.cache.val = s.nd.cache.val.set place.val n' := by
    rw [← hs'_eq]; dsimp only
    have hb : (back1 n').val = s.nd.cache.val.set place.val n' := by
      rw [show back1 n' = s.nd.cache.to_slice.set place n' from congrFun hbv n', slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
  have hget_c : s.nd.cache.val[place.val]'(by omega) = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1; exact (Option.some.inj h1).symm
  have hsum_lt : (s'.nd.cache.val.map LinkLayerProgress.cacheSlotWeight).sum <
      (s.nd.cache.val.map LinkLayerProgress.cacheSlotWeight).sum := by
    rw [hcache'_val]
    have hsm := sum_map_set_local LinkLayerProgress.cacheSlotWeight s.nd.cache.val place.val n' (by omega)
    rw [hget_c] at hsm
    have hw_lt : LinkLayerProgress.cacheSlotWeight n' < LinkLayerProgress.cacheSlotWeight n := by
      unfold LinkLayerProgress.cacheSlotWeight
      have hnz_b : (n.address == 0#u128) = false := beq_false_of_ne hn_nz
      have hn'_a : n'.address = n.address := by dsimp only [n']; rw [heneq]
      have hn'_r : n'.entry.reach = n.entry.reach := by dsimp only [n']; rw [heneq]
      have hn'_f : n'.failed = n.failed := by dsimp only [n']; rw [heneq]
      rw [hn'_a, hnz_b, hn'_r, hn'_f, hlive]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hreach_ip with hr | hr <;> rw [hr]
      · cases hwn : n.want_ns with
        | Nothing => exact absurd hwn hn_want
        | Multicast | Unicast => dsimp only [n']; simp only [hi1_val]; omega
      · cases hwn : n.want_ns with
        | Nothing => exact absurd hwn hn_want
        | Multicast | Unicast => dsimp only [n']; simp only [hi1_val]; omega
    omega
  have hunres_eq : LinkLayerProgress.unresolvedNoCacheCount s' = LinkLayerProgress.unresolvedNoCacheCount s := by
    unfold LinkLayerProgress.unresolvedNoCacheCount
    have how_eq : s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
      rw [← hs'_eq]; exact ⟨rfl, rfl, rfl⟩
    rw [how_eq.1, how_eq.2.1, how_eq.2.2]
    apply List.countP_congr
    intro x _
    cases x with
    | Arp _ => rfl
    | Nd frame =>
      cases htarget : frame.target_link with
      | Known => simp only [LinkLayerProgress.resolveWithoutLive, htarget]
      | Resolve =>
        simp only [LinkLayerProgress.resolveWithoutLive, htarget, hcache'_val]
        have hsame :
            LinkLayerProgress.liveCacheMatches frame.destination n' =
              LinkLayerProgress.liveCacheMatches frame.destination n := by
          dsimp only [LinkLayerProgress.liveCacheMatches, n']
          rw [heneq]
        rw [LinkLayerProgress.cacheAny_set_eq hn hsame]
  have hcore_lt : LinkLayerWakeProgress.coreWakeRank s' < LinkLayerWakeProgress.coreWakeRank s := by
    unfold LinkLayerWakeProgress.coreWakeRank LinkLayerWakeProgress.knownNdCount
    have hf : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
        s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
      rw [← hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hunres_eq, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2]
    omega
  have hrest_eq : s'.owed_len = s.owed_len ∧
      LinkLayerWakeProgress.dadUnsentCount s' = LinkLayerWakeProgress.dadUnsentCount s ∧
      LinkLayerWakeProgress.rsBurst s' = LinkLayerWakeProgress.rsBurst s ∧
      LinkLayerWakeProgress.arpBurst s' = LinkLayerWakeProgress.arpBurst s := by
    unfold LinkLayerWakeProgress.dadUnsentCount LinkLayerWakeProgress.rsBurst LinkLayerWakeProgress.arpBurst
    rw [← hs'_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  unfold LinkLayerWakeProgress.linkBurst
  rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2.1, hrest_eq.2.2.2]; omega

theorem emit_rs_burst_lt {s s' : ArrayLink} (out out' : Slice U8)
    (hready : LinkLayerNdWire.rsReadyPred s s.now)
    (hemit : discovery.Link.emit_rs Mem s s.now out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  obtain ⟨hsol_ne, hsol_lt3, -⟩ := hready
  unfold discovery.Link.emit_rs at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair] at hemit
  obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
  obtain ⟨i, hi, hiv⟩ := LinkStationSend.ok_of_spec
    (U8.add_spec (x := s.nd.solicitations) (y := 1#u8) (by scalar_tac))
  rw [hi, Std.bind_ok] at hemit
  obtain ⟨⟨_, i1⟩, -, hemit⟩ := bind_ok_elim hemit
  simp only [uncurry_apply_pair] at hemit
  obtain ⟨due', -, hemit⟩ := bind_ok_elim hemit
  rw [ok.injEq, Prod.mk.injEq] at hemit
  obtain ⟨hs'_eq, -⟩ := hemit
  have hsol_b : (s.nd.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne hsol_ne
  have hcore_le : LinkLayerWakeProgress.coreWakeRank s' ≤ LinkLayerWakeProgress.coreWakeRank s := by
    unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount LinkLayerWakeProgress.knownNdCount
    rw [← hs'_eq]; dsimp only; rw [hsol_b]
    cases (i1 == core.num.U64.MAX) <;> simp
  have hrs_lt : LinkLayerWakeProgress.rsBurst s' < LinkLayerWakeProgress.rsBurst s := by
    unfold LinkLayerWakeProgress.rsBurst
    rw [← hs'_eq]; dsimp only; rw [hsol_b]
    have hiv' : i.val = s.nd.solicitations.val + 1 := by simpa using hiv
    cases (i1 == core.num.U64.MAX) <;> simp <;> omega
  have hrest_eq : s'.owed_len = s.owed_len ∧
      LinkLayerWakeProgress.dadUnsentCount s' = LinkLayerWakeProgress.dadUnsentCount s ∧
      LinkLayerWakeProgress.arpBurst s' = LinkLayerWakeProgress.arpBurst s := by
    unfold LinkLayerWakeProgress.dadUnsentCount LinkLayerWakeProgress.arpBurst
    rw [← hs'_eq]; exact ⟨rfl, rfl, rfl⟩
  unfold LinkLayerWakeProgress.linkBurst
  rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2]; omega

theorem write_request_burst_lt {s s' : ArrayLink} (idx : Usize) (out out' : Slice U8)
    (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx) (hidx_lt : idx.val < 8)
    (hwr : fictionet_layer_link.Link.write_request Mem s out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  obtain ⟨idx', wanted_post⟩ := wanted_spec s s.now
  have hidx' := wanted_post.run
  have hok := wanted_post.found
  rw [hwanted, ok.injEq] at hidx'; subst hidx'
  obtain ⟨-, -, n, hn_get, hku, hwy, htries, -⟩ := hok hidx_lt
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  unfold fictionet_layer_link.Link.write_request at hwr
  rw [hwanted, Std.bind_ok, neighbours_len_eq, Std.bind_ok] at hwr
  have hne8 : idx ≠ 8#usize := fun e => by rw [e] at hidx_lt; simp at hidx_lt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne8)] at hwr
  simp only [mem_nb_ref, mem_nb_mut, mem_addrs_ref, array_as_ref_eq, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hwr
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  obtain ⟨⟨n1, back1⟩, hmut, hn1v, hbv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  rw [hmut, Std.bind_ok] at hwr
  simp only [uncurry_apply_pair] at hwr
  have hn1_eq : n1 = n := by
    have h1 := List.getElem?_eq_getElem (l := s.neighbours.val) (i := idx.val) (by omega)
    rw [hn_get] at h1; simp only [Array.val_to_slice] at hn1v; rw [hn1v]; exact (Option.some.inj h1).symm
  obtain ⟨sent, hsent_run, hwr⟩ := bind_ok_elim hwr
  have hsent_val : sent.val = n.sent.val + 1 := by
    obtain ⟨count, hcount, hcount_val⟩ := LinkStationSend.ok_of_spec
      (U8.add_spec (x := n.sent) (y := 1#u8) (by scalar_tac))
    rw [hn1_eq, hcount, ok.injEq] at hsent_run
    subst count
    exact hcount_val
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  rw [ok.injEq, Prod.mk.injEq] at hwr
  obtain ⟨hs'_eq, -⟩ := hwr
  let n_new : Neighbour := { n1 with sent, asked := .At s.now }
  have hnb'_val : s'.neighbours.val = s.neighbours.val.set idx.val n_new := by
    rw [← hs'_eq]; dsimp only
    have hb : (back1 n_new).val = s.neighbours.val.set idx.val n_new := by
      rw [show back1 n_new = s.neighbours.to_slice.set idx n_new from congrFun hbv n_new, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.neighbours _ (by rw [hb, List.length_set, hnb8]; rfl)).trans hb
  have hget_nb : s.neighbours.val[idx.val]'(by omega) = n := by
    have h1 := List.getElem?_eq_getElem (l := s.neighbours.val) (i := idx.val) (by omega)
    rw [hn_get] at h1; exact (Option.some.inj h1).symm
  have harp_lt : LinkLayerWakeProgress.arpBurst s' < LinkLayerWakeProgress.arpBurst s := by
    unfold LinkLayerWakeProgress.arpBurst
    rw [hnb'_val]
    have hsum := sum_map_set_local LinkLayerWakeProgress.arpSlotBurst
      s.neighbours.val idx.val n_new (by omega)
    rw [hget_nb] at hsum
    have hweight : LinkLayerWakeProgress.arpSlotBurst n_new <
        LinkLayerWakeProgress.arpSlotBurst n := by
      simp only [LinkLayerWakeProgress.arpSlotBurst, n_new, hn1_eq, hku, hwy, hsent_val]
      omega
    omega
  have hrest_eq : LinkLayerWakeProgress.coreWakeRank s' = LinkLayerWakeProgress.coreWakeRank s ∧
      s'.owed_len = s.owed_len ∧
      LinkLayerWakeProgress.dadUnsentCount s' = LinkLayerWakeProgress.dadUnsentCount s ∧
      LinkLayerWakeProgress.rsBurst s' = LinkLayerWakeProgress.rsBurst s := by
    unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount
      LinkLayerWakeProgress.knownNdCount LinkLayerWakeProgress.dadUnsentCount
      LinkLayerWakeProgress.rsBurst
    rw [← hs'_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  unfold LinkLayerWakeProgress.linkBurst
  rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2.1, hrest_eq.2.2.2]; omega

/-- Postcondition for a device-refused send in `header` `.Now`. -/
structure HeaderNowDeviceRefusedPost (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32)
    (f : fictionet_interface_datagrams.SendRefusal) : Prop where
  step : _root_.Link.Calls.Step c q
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) q
  below_eq : (_root_.Link.Calls.rfc c).below
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.deviceRefused (readSendRefusal f)]
  above_eq : (_root_.Link.Calls.rfc c).above
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.sendRequest (readAddress rq.next_hop) rq.bytes.val]
  up_eq : (_root_.Link.Calls.rfc c).up
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.sendRefused (readSendRefusal f)]
  down_eq : (_root_.Link.Calls.rfc c).down
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
    [.deviceRequest]
  time_none : (_root_.Link.Calls.rfc c).time
    (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) = none
  inv : StateInv c s q

theorem header_now_device_refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (f : fictionet_interface_datagrams.SendRefusal) :
    HeaderNowDeviceRefusedPost c s q rq f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

/-- `header` returning `.Now hd` for IPv4 implies `rq.bytes.val ≤ 1500`. -/
theorem header_v4_now_le_mtu {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hhop : rq.next_hop = .V4 a)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (hhdr : linkLayer.header s rq = ok (.Now hd)) :
    rq.bytes.val ≤ 1500 := by
  have heth := LinkStationSend.header_eth Mem s rq a inv.medium hhop
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = _ at hhdr
  rw [heth] at hhdr
  by_contra hgt
  have hgt_u32 : rq.bytes > MTU := by
    have hmtu : MTU.val = 1500 := by simp [MTU]
    scalar_tac
  simp only [hgt_u32, ↓reduceIte, ok.injEq] at hhdr
  cases hhdr

/-- `pad` commutes with `List.map Link.ofWire`. -/
theorem pad_map_ofWire (n : Nat) (l : List U8) :
    (Machines.Calls.pad n l).map _root_.Link.ofWire =
      l.map _root_.Link.ofWire ++ List.replicate (n - l.length) 0 := by
  simp [Machines.Calls.pad, List.map_append, List.map_replicate, _root_.Link.ofWire]

/-- Helper: `request_header` keeps `arp_due < U64.max` in all 3 cases produced by `resolve4`. -/
theorem request_header_busy_of_resolve4 {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {s' : ArrayLink}
    (harp_lt : s.arp_due.val < U64.max)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hcond :
      (s.addresses_len.val = 0 ∧ ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val) ∨
      (s.addresses_len.val > 0 ∧
        ((∃ n ∈ s.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
          (s.now.val ≥ U64.max - 1 ∧
            fictionet_layer_link.Link.free_place Mem s s.now = ok 8#usize)))) :
    s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val := by
  by_cases queued : 0 < s'.owed_up_len.val
  · exact Or.inr queued
  left
  have empty : s'.owed_up_len.val = 0 := by omega
  have noDue := (LinkLayerProgress.request_header_none_exact inv hreq).noFailure
  unfold fictionet_layer_link.Link.request_header at hreq
  by_cases hlt : s.now < s.arp_due
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hreq
    rw [ok.injEq, Prod.mk.injEq] at hreq
    obtain ⟨-, rfl⟩ := hreq
    exact harp_lt
  · have active : s.arp_due.val ≤ s.now.val := Nat.le_of_not_gt hlt
    have blocked := fail_due_arp_stalled s s.now (Or.inr (noDue active empty))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), blocked, Std.bind_ok] at hreq
    obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
    have hidx := wanted_post.run
    rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok] at hreq
    by_cases h8 : idx = 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)] at hreq
      obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec s
      rw [hdue, Std.bind_ok, unheld_live_spec, Std.bind_ok] at hreq
      have hmax := u64_max_val; have hnat := u64_max_nat
      obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
      have hm1_nat : m1.val = U64.max - 1 := by
        have : (1#u64).val = 1 := rfl; omega
      rcases hcond with ⟨h0, u, hu, hlive⟩ | ⟨hpos, ⟨n, hn, hku, hwy⟩ | ⟨hge_m1, hfp8⟩⟩
      · have h0u : s.addresses_len = 0#usize := UScalar.eq_of_val_eq h0
        simp only [h0u, hu, hlive, decide_true, Bool.true_and, ↓reduceIte] at hreq
        obtain ⟨unh, hunh, -⟩ := when_ready_at_spec (.At u) s.keep_ms
        rw [hunh, Std.bind_ok] at hreq
        obtain ⟨unh1, hunh1, hunh1_lt⟩ : ∃ unh1 : U64,
            (if unh = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unh) = ok unh1 ∧
            unh1.val < U64.max := by
          by_cases hm : unh = core.num.U64.MAX
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
            exact ⟨m1, hm1, by omega⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
            have hne : unh.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
            have hb : unh.val ≤ U64.max := by have := unh.hBounds; simp [UScalarTy.numBits] at *; omega
            exact ⟨unh, rfl, by omega⟩
        rw [hunh1, Std.bind_ok] at hreq
        have hdue_max : due.val = U64.max := hdue0 h0
        have hunh1_lt_due : unh1 < due := by scalar_tac
        rw [ite_eq_left_of_eq_true _ _ (eq_true hunh1_lt_due), Std.bind_ok, hm1, Std.bind_ok] at hreq
        obtain ⟨fp, hfp, -, -, -⟩ := free_place_spec s s.now
        rw [hfp, Std.bind_ok] at hreq
        have hne_max : unh1 ≠ core.num.U64.MAX := fun e => by rw [e, hmax] at hunh1_lt; omega
        simp only [hne_max, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Std.bind_ok, ok.injEq, Prod.mk.injEq] at hreq
        obtain ⟨-, rfl⟩ := hreq
        exact hunh1_lt
      · have hne0 : s.addresses_len ≠ 0#usize := fun e => by rw [e] at hpos; simp at hpos
        simp only [hne0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Std.bind_ok, hm1] at hreq
        obtain ⟨fp, hfp, -, -, -⟩ := free_place_spec s s.now
        rw [hfp, Std.bind_ok] at hreq
        have hdue_lt : due.val < U64.max := by
          have hb := (hduepos hpos).1 n hn hku hwy
          unfold activeAt at hb; omega
        have hdue_ne : due ≠ core.num.U64.MAX := fun e => by rw [e, hmax] at hdue_lt; omega
        simp only [hdue_ne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          ok.injEq, Prod.mk.injEq] at hreq
        obtain ⟨-, rfl⟩ := hreq
        exact hdue_lt
      · have hne0 : s.addresses_len ≠ 0#usize := fun e => by rw [e] at hpos; simp at hpos
        simp only [hne0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Std.bind_ok, hm1, hfp8] at hreq
        split at hreq
        · rw [ok.injEq, Prod.mk.injEq] at hreq; obtain ⟨-, rfl⟩ := hreq; rw [hm1_nat]; omega
        · rename_i hnc
          rw [ok.injEq, Prod.mk.injEq] at hreq; obtain ⟨-, rfl⟩ := hreq
          have hne_max : due ≠ core.num.U64.MAX := by
            intro hm; apply hnc
            simp only [hm, decide_true, Bool.true_and]
            have : s.now ≥ m1 := by scalar_tac
            simp [this]
          have hne_val : due.val ≠ U64.max := fun e => hne_max (UScalar.eq_of_val_eq (by rw [e, hmax]))
          have hb : due.val ≤ U64.max := by have := due.hBounds; simp [UScalarTy.numBits] at *; omega
          exact Nat.lt_of_le_of_ne hb hne_val
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h8), ok.injEq, Prod.mk.injEq] at hreq
      cases hreq.1

/-! ### Unconditional `now`, `rsFields`, and `SolicitAtInv` preservation across all `Link` operations -/

abbrev LinkTuple39 :=
  Medium × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array U32 5#usize × Std.Array Neighbour 8#usize × U64 × Std.Array nd.Own 4#usize × Usize ×
    Std.Array nd.Neighbour6 8#usize × Std.Array nd.Router6 2#usize × U64 × U64 × U64 ×
    U8 × U32 × U8 × nd.Loopback × U8 × U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 × U64 × Std.Array nd.Dest6 8#usize ×
    nd.Enabled × U64 × U64 × When × When × Usize × Std.Array Owed 8#usize × Usize ×
    Usize × Std.Array OwedUp 32#usize × Usize × Usize × U64 × U64 × When × U64

def tuple18NowRs (r : LinkLayerNdCore.LinkStateFields) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, n, _, _, _, _, _, _, now_v, _, _, _) := r
  (now_v, rsFields n)

def tuple39NowRs (r : LinkTuple39) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, i20, _, _, _) := r
  (i20, (i9, i10, i13, i14, w))

private theorem result_le_ok {α : Type} {t : Result α} {y : α}
    (hle : @Lean.Order.PartialOrder.rel (Result α) _ t (ok y)) :
    t = .div ∨ t = ok y := by
  open Aeneas.Data.Coinductive in
  let headOf : (PF.P (ITreeF RustEffect α)).Obj (CoInd (ITreeF RustEffect α)) → (PF.P (ITreeF RustEffect α)).In
    | PFunctor.Obj.obj i _ => i
  cases ht : t with
  | div => exact Or.inl rfl
  | ret x =>
    rw [ht] at hle
    have hle' : CoInd.le (ITreeF RustEffect α) (ITree.ret x) (ITree.ret y) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · exfalso
      have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.ret, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · right
      cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy
      cases hxy; rfl
  | vis e k =>
    exfalso
    rw [ht] at hle
    have hle' : CoInd.le (ITreeF RustEffect α)
        (ITree.vis (E := RustEffect) e (fun o => by unfold Result at k; exact k o)) (ITree.ret y) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.vis, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.vis, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy

theorem result_admissible_ok {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun r : Result α => ∀ y, r = ok y → P y) := by
  open Aeneas.Data.Coinductive in
  let headOf : (PF.P (ITreeF RustEffect α)).Obj (CoInd (ITreeF RustEffect α)) → (PF.P (ITreeF RustEffect α)).In
    | PFunctor.Obj.obj i _ => i
  intro c hc hall y hy
  by_cases hne : ∃ t, c t ∧ t ≠ .div
  · obtain ⟨t, hct, htne⟩ := hne
    have hsup : @Lean.Order.PartialOrder.rel (Result α) _ t (Lean.Order.CCPO.csup hc) :=
      ((Lean.Order.CCPO.csup_spec hc (Lean.Order.CCPO.csup hc)).mp
        Lean.Order.PartialOrder.rel_refl) t hct
    rw [hy] at hsup
    rcases result_le_ok hsup with rfl | rfl
    · exact absurd rfl htne
    · exact hall (ok y) hct y rfl
  · exfalso
    have hbot : ∀ t, c t → @Lean.Order.PartialOrder.rel (Result α) _ t .div := by
      intro t hct
      have : t = .div := by by_contra h; exact hne ⟨t, hct, h⟩
      rw [this]
    have hle := (Lean.Order.CCPO.csup_spec hc .div).mpr hbot
    rw [hy] at hle
    have hle' : CoInd.le (ITreeF RustEffect α) (ITree.ret y) (ITree.div : ITree RustEffect α) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.ret, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.div, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy

theorem queue_up_now_rs {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.queue_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem owe_up_now_rs {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.owe_up at h
  exact queue_up_now_rs h

theorem pop_owed_now_rs {s s' : ArrayLink} {off : Usize} {item : Owed}
    (h : Link.pop_owed Mem s off = ok (item, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem owe_now_rs {s s' : ArrayLink} {item : Owed} {b : Bool}
    (h : Link.owe Mem s item = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.owe at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem schedule_now_rs {s s' : ArrayLink} {at' : U64}
    (h : Link.schedule Mem s at' = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩)

theorem note_ns_evicted_now_rs {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

theorem drop_router_rs {n n' : ArrayNd} {r : U128}
    (h : nd.Nd.drop_router Mem n r = ok n') : rsFields n' = rsFields n := by
  have hloop : ∀ (st : ArrayNd) (k : Usize) (res : ArrayNd),
      nd.Nd.drop_router_loop st r k = ok res → rsFields res = rsFields st := by
    delta nd.Nd.drop_router_loop
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayNd → Usize → Result ArrayNd) =>
        ∀ st k res, f st k = ok res → rsFields res = rsFields st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayNd) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : ArrayNd => rsFields res = rsFields st))
      ?_
    intro f ih st k res hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        have hr := ih _ k1 res hres
        exact hr
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]
  unfold nd.Nd.drop_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · exact hloop n 0#usize n' h

theorem set_dest_rs {n n' : ArrayNd} {dst hop : U128}
    (h : nd.Nd.set_dest Mem n dst hop = ok n') : rsFields n' = rsFields n := by
  unfold nd.Nd.set_dest at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨n1, _, hn1, h⟩ := bind_pair_ok_elim h
    have h1 : rsFields n1 = rsFields n := by
      split at hn1
      · obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
        obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
        rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]; rfl
      · rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; exact h1

theorem remove_router_now_rs {s s' : ArrayLink} {r : U128}
    (h : discovery.Link.remove_router Mem s r = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨n1, hdrop, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    exact ⟨rfl, by simpa [rsFields] using drop_router_rs hdrop⟩

theorem drop_owed_na_to_now_rs {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st dst size k = ok res →
      tuple18NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple18NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple18NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        have hp := pop_owed_now_rs hpop
        exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

theorem drop_owed_na_now_rs {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.drop_owed_na Mem s addr = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_loop Mem st addr size k = ok res →
      tuple18NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_loop
    unfold discovery.Link.drop_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple18NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple18NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        have hp := pop_owed_now_rs hpop
        exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

end LinkLayerTop

import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.Takes
import Library
import LinkLayer.Lemmas.U64

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `wrapping6_rs_eq`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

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
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).destinations6.val ≤ 8 ∧ ($config).owed.val ≤ 8)

theorem expire_anycast_owed_now_rs {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v, _, _, _, _, _, _, _, now_v, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

private theorem resolve_owed_na_now_rs {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now dst link size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
      | Nd _ =>
        dsimp only at hres
        split at hres
        · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            have hp := pop_owed_now_rs hpop
            exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have hr := ih _ k1 res hres
            exact hr
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have hn := hloop en.link (Slice.len sl) s 0#usize res hlp
    rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v, _, _, _, _, _, _, _, now_v, _, _⟩
    rw [← ok.injEq.mp h]
    exact Prod.mk.inj hn

private theorem finish_apply6_now_rs {s s' : ArrayLink} {now : U64} {at' : Usize} {pl : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' pl = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨n0, _, _, _, _, _⟩, hn0, h⟩ := bind_ok_elim h
  have hn0_rs : rsFields n0 = rsFields s.nd := by
    split at hn0
    · obtain ⟨_, -, hn0⟩ := bind_ok_elim hn0
      obtain ⟨⟨_, _⟩, -, hn0⟩ := bind_ok_elim hn0
      obtain ⟨n1, _, hn1, hn0⟩ := bind_pair_ok_elim hn0
      have hn1_eq : n1 = s.nd := by
        split at hn1
        · obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
          obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
          rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
        · rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
      rw [ok.injEq, Prod.mk.injEq] at hn0; rw [← hn0.1, hn1_eq]
    · rw [ok.injEq, Prod.mk.injEq] at hn0; rw [← hn0.1]
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hsc1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now ∧ rsFields s1.nd = rsFields s.nd := by
    have := schedule_now_rs hsc1
    exact ⟨this.1, (by simpa [rsFields] using this.2 : rsFields s1.nd = rsFields n0).trans hn0_rs⟩
  have h2 : s2.now = s1.now ∧ rsFields s2.nd = rsFields s1.nd := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_now_rs hs2
  have h3 := resolve_owed_na_now_rs h
  exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

private theorem fail_resolution6_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
    (run : discovery.Link.fail_resolution6 Mem s now addr = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.fail_resolution6 at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, queued, append, run⟩ := bind_pair_ok_elim run
  have appended := queue_up_now_rs append
  split at run
  · obtain ⟨kept, drop, run⟩ := bind_ok_elim run
    have dropped := drop_owed_na_to_now_rs drop
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    split at run
    · obtain ⟨_, -, run⟩ := bind_ok_elim run
      obtain ⟨_, -, run⟩ := bind_ok_elim run
      obtain ⟨_, _, -, run⟩ := bind_pair_ok_elim run
      obtain ⟨_, _, -, run⟩ := bind_pair_ok_elim run
      have scheduled := schedule_now_rs run
      exact ⟨scheduled.1.trans (dropped.1.trans appended.1),
        scheduled.2.trans (dropped.2.trans appended.2)⟩
    · rw [← ok.injEq.mp run]
      exact ⟨dropped.1.trans appended.1, dropped.2.trans appended.2⟩
  · rw [← ok.injEq.mp run]
    exact appended

theorem apply6_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
    {after1 : Option nd.Entry} {act : nd.Actions} {conf : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now addr after1 act conf = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.apply6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now ∧ rsFields s1.nd = rsFields s.nd := by
    split at hs1
    · exact remove_router_now_rs hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have failed := fail_resolution6_now_rs h
    exact ⟨failed.1.trans h1.1, failed.2.trans h1.2⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    cases after1 with
    | none =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s3, hne, h⟩ := bind_ok_elim h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        have h3 := note_ns_evicted_now_rs hne
        exact ⟨h3.1.trans h1.1, by simpa [rsFields] using h3.2.trans h1.2⟩
      · rw [ok.injEq] at h; rw [← h]
        exact ⟨h1.1, h1.2⟩
    | some en =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq] at h; rw [← h]; exact ⟨h1.1, h1.2⟩
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          have h3 : s3.now = s1.now ∧ rsFields s3.nd = rsFields s1.nd := by
            split at hs3
            · exact note_ns_evicted_now_rs hs3
            · rw [ok.injEq] at hs3; rw [← hs3]; exact ⟨rfl, rfl⟩
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_elim h
          have h5 := finish_apply6_now_rs h
          exact ⟨h5.1.trans (h3.1.trans h1.1),
                 h5.2.trans (h3.2.trans h1.2)⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
        have h3 : s3.now = s1.now ∧ rsFields s3.nd = rsFields s1.nd := by
          split at hs3
          · exact note_ns_evicted_now_rs hs3
          · rw [ok.injEq] at hs3; rw [← hs3]; exact ⟨rfl, rfl⟩
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_elim h
        have h5 := finish_apply6_now_rs h
        exact ⟨h5.1.trans (h3.1.trans h1.1),
               h5.2.trans (h3.2.trans h1.2)⟩

private theorem dad_timer_now_rs {s s' : ArrayLink} {now : U64} {at' : Usize}
    (h : discovery.Link.dad_timer Mem s now at' = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, s1, how, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    have ha := owe_up_now_rs how
    exact ⟨ha.1, by simpa [rsFields] using ha.2⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

private theorem neighbour_timer_now_rs {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_now_rs h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_now_rs h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_now_rs h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_now_rs h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_now_rs h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

theorem timers_now_solicit {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') :
    s'.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s') := by
  have hloop0 : ∀ (st : ArrayLink) (at' : Usize) (res : LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at' = ok res →
      tuple38NowRs res = (st.now, rsFields st.nd) := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
        ∀ st at' res, f st at' = ok res → tuple38NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 => tuple38NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st at' res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.now = st.now ∧ rsFields st1.nd = rsFields st.nd := by
        split at hst1
        · exact dad_timer_now_rs hst1
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 at1 res hres).trans (Prod.ext h1.1 h1.2)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop1 : ∀ (st : ArrayLink) (pl : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.timers_loop1 Mem st now pl = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st pl res, f st pl = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st pl res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.now = st.now ∧ rsFields st1.nd = rsFields st.nd := by
        split at hst1
        · obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_now_rs hst1
            · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
        · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
      obtain ⟨pl1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 pl1 res hres).trans (Prod.ext h1.1 h1.2)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  have hloop2 : ∀ (st : ArrayNd) (r : Usize) (res : ArrayNd),
      discovery.Link.timers_loop2 Mem st now r = ok res →
      rsFields res = rsFields st := by
    delta discovery.Link.timers_loop2
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayNd → Usize → Result ArrayNd) =>
        ∀ st r res, f st r = ok res → rsFields res = rsFields st)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayNd) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : ArrayNd => rsFields res = rsFields st))
      ?_
    intro f ih st r res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨p22, hp22, hres⟩ := bind_ok_elim hres
      rcases p22 with ⟨t, i1, t1, t2, i2, i3, i4, i5, i6, i7, l, i8, i9, i10, i11, a, e, i12, i13, w, w1, i14⟩
      have hrs_p : (i8, i9, i12, i13, w) = rsFields st := by
        split at hp22
        · obtain ⟨⟨_, _⟩, -, hp22⟩ := bind_ok_elim hp22
          obtain ⟨_, -, hp22⟩ := bind_ok_elim hp22
          obtain ⟨n1, hdrop, hp22⟩ := bind_ok_elim hp22
          obtain ⟨_, -, hp22⟩ := bind_ok_elim hp22
          have h := ok.injEq.mp hp22
          have h1 : (i8, i9, i12, i13, w) = rsFields n1 := by
            rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, rfl, rfl, -, -, -, -, rfl, rfl, rfl, -, -⟩; rfl
          exact h1.trans (by simpa [rsFields] using drop_router_rs hdrop)
        · have h := ok.injEq.mp hp22
          rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, rfl, rfl, -, -, -, -, rfl, rfl, rfl, -, -⟩; rfl
      obtain ⟨r1, -, hres⟩ := bind_ok_elim hres
      exact (ih _ r1 res hres).trans hrs_p
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.timers at h
  obtain ⟨res0, hl0, h⟩ := bind_ok_elim h
  have hn0 := Prod.mk.inj (hloop0 s 0#usize res0 hl0)
  rcases res0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, _, now0, _, _⟩
  obtain ⟨res1, hl1, h⟩ := bind_ok_elim h
  have hn1 := Prod.mk.inj (hloop1 _ 0#usize res1 hl1)
  rcases res1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n0, _, _, _, _, _, _, _, now1, _, _⟩
  obtain ⟨n1, hl2, h⟩ := bind_ok_elim h
  have hn2 := hloop2 n0 0#usize n1 hl2
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨i33, hi33, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [← ok.injEq.mp h]
  refine ⟨hn1.1.trans hn0.1, fun hsol => ?_⟩
  have hrs_n1 : rsFields n1 = rsFields s.nd := hn2.trans (hn1.2.trans hn0.2)
  split at hi33
  · rw [ok.injEq] at hi33; subst hi33
    intro hc; exact absurd rfl hc
  · rw [ok.injEq] at hi33; subst hi33
    exact solicitAtInv_of_rsFields (by simpa [rsFields] using hrs_n1) hsol

private theorem resolve6_now_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
    (h : discovery.Link.resolve6_now Mem s now addr = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨s1, hne, h⟩ := bind_ok_elim h
          have h1 := note_ns_evicted_now_rs hne
          obtain ⟨⟨_, as_mut_back⟩, -, h⟩ := bind_ok_elim h
          obtain ⟨s2, -, h⟩ := bind_ok_elim h
          generalize as_mut_back s2 = t at h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact ⟨h1.1, by simpa [rsFields] using h1.2⟩
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact ⟨h1.1, by simpa [rsFields] using h1.2⟩
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              have h2 := apply6_now_rs h
              exact ⟨h2.1.trans h1.1, h2.2.trans (by simpa [rsFields] using h1.2)⟩
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact apply6_now_rs h
        · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

theorem resolve6_now_solicit {s s' : ArrayLink} {now : U64} {addr : U128}
    (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    s'.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s') := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, id⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : s1.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s1) := by
      split at hs1
      · exact timers_now_solicit hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, id⟩
    have h2 := resolve6_now_now_rs h
    exact ⟨h2.1.trans h1.1, fun hsol => solicitAtInv_of_rsFields h2.2 (h1.2 hsol)⟩

theorem drop_oldest_unresolved_now_rs {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.drop_oldest_unresolved Mem s addr = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ m rl a t i broadcasts bcc bcl t1 nu nh i1 i_unr n t2 i2 i3 a1 i4 i5 upwardNotices i6 i7 i8 size k res,
      discovery.Link.drop_oldest_unresolved_loop Mem m rl a t i broadcasts bcc bcl t1 nu nh i1 i_unr n t2 i2 i3 a1 i4 i5 upwardNotices i6 i7 i8 addr size k = ok res →
      res.now = i6 ∧ rsFields res.nd = rsFields n := by
    intro m rl a t i broadcasts bcc bcl t1 nu nh i1 i_unr n t2 i2 i3 a1 i4 i5 upwardNotices i6 i7 i8 size
    delta discovery.Link.drop_oldest_unresolved_loop
    refine Lean.Order.fix_induct _
      (motive := fun (f : Usize → Result ArrayLink) =>
        ∀ k res, f k = ok res → res.now = i6 ∧ rsFields res.nd = rsFields n)
      (Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : ArrayLink => res.now = i6 ∧ rsFields res.nd = rsFields n))
      ?_
    intro f ih k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        rw [ok.injEq] at hres; rw [← hres]; exact pop_owed_now_rs hpop
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; exact ⟨rfl, rfl⟩
  unfold discovery.Link.drop_oldest_unresolved at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  exact hloop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem prune_owed_now_solicit {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') :
    s'.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s') := by
  have hloop0 : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.prune_owed_loop0 Mem st now size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.prune_owed_loop0
    unfold discovery.Link.prune_owed_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.now = st.now ∧ rsFields st1.nd = rsFields st.nd := by
        cases item with
        | Arp _ => rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
        | Nd _ =>
          dsimp only at hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · exact resolve6_now_now_rs hst1
          · rw [ok.injEq] at hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
      obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 k1 res hres).trans (Prod.ext h1.1 h1.2)
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s1) := by
    split at hs1
    · exact timers_now_solicit hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, id⟩
  obtain ⟨s2, hexp, h⟩ := bind_ok_elim h
  have h2 := expire_anycast_owed_now_rs hexp
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res0, hlp0, h⟩ := bind_ok_elim h
  have hn0 := hloop0 (Slice.len sl) s2 0#usize res0 hlp0
  rcases res0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v0, _, _, _, _, _, _, _, now_v0, _, _⟩
  have hn0_eq := Prod.mk.inj hn0
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [← ok.injEq.mp h]
  refine ⟨hn0_eq.1.trans (h2.1.trans h1.1), fun hsol => ?_⟩
  exact solicitAtInv_of_rsFields (hn0_eq.2.trans h2.2) (h1.2 hsol)

theorem confirm6_rs_eq {s s' : ArrayLink} {now : U64} {cf : fictionet_interface_packets.Confirm}
    (h : discovery.Link.confirm6 Mem s now cf = ok s') : rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.confirm6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  exact (apply6_now_rs h).2

private theorem sending6_rs_eq {s s' : ArrayLink} {now : U64} {addr dst : U128}
    (h : discovery.Link.sending6 Mem s now addr dst = ok s') : rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : rsFields s1.nd = rsFields s.nd := by
    split at hs1
    · obtain ⟨n1, hsd, hs1⟩ := bind_ok_elim hs1
      rw [ok.injEq] at hs1; rw [← hs1]; exact set_dest_rs hsd
    · rw [ok.injEq] at hs1; rw [← hs1]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 : rsFields s2.nd = rsFields s1.nd := by
      split at hs2
      · exact (neighbour_timer_now_rs hs2).2
      · rw [ok.injEq] at hs2; rw [← hs2]
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      exact (apply6_now_rs h).2.trans (h2.trans h1)
    · rw [ok.injEq] at h; rw [← h]; exact h2.trans h1

theorem wrapping6_rs_eq {s s' : ArrayLink} {now : U64} {hop : U128} {out : Slice U8}
    (h : Link.wrapping6 Mem s now hop out = ok s') : rsFields s'.nd = rsFields s.nd := by
  unfold Link.wrapping6 at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  rw [advance_spec, ok.injEq] at hadv
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  have h2 := sending6_rs_eq h
  rw [← hadv] at h2; exact h2

theorem request_preserves_solicitAtInv {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request Mem s now rq = ok s') (hsol : SolicitAtInv s) :
    SolicitAtInv s' := by
  have hwo : ∀ (st st' : ArrayLink) (addr : U128),
      discovery.Link.withdraw_own Mem st addr = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' addr hwo
    unfold discovery.Link.withdraw_own at hwo
    obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
    split at hwo
    · rw [ok.injEq] at hwo; rw [← hwo]
    · obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
      obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
      obtain ⟨⟨_, _⟩, -, hwo⟩ := bind_ok_elim hwo
      obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
      obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
      obtain ⟨_, -, hwo⟩ := bind_ok_elim hwo
      rw [ok.injEq] at hwo; rw [← hwo]; rfl
  have hno : ∀ (st st' : ArrayLink) (own : nd.Own) (addr : U128) (anyc : Bool),
      discovery.Link.new_own Mem st now addr anyc = ok (own, st') → rsFields st'.nd = rsFields st.nd := by
    intro st st' own addr anyc hno
    unfold discovery.Link.new_own at hno
    obtain ⟨_, _, hm, hno⟩ := bind_pair_ok_elim hno
    obtain ⟨_, -, hno⟩ := bind_ok_elim hno
    split at hno
    · obtain ⟨_, -, hno⟩ := bind_ok_elim hno
      obtain ⟨s1, hsc, hno⟩ := bind_ok_elim hno
      rw [ok.injEq, Prod.mk.injEq] at hno; rw [← hno.2]
      exact (schedule_now_rs hsc).2
    · rw [ok.injEq, Prod.mk.injEq] at hno; rw [← hno.2]
  unfold discovery.Link.request at h
  cases rq with
  | Withdraw addr =>
    unfold discovery.Link.withdraw at h
    obtain ⟨s1, hd, h⟩ := bind_ok_elim h
    exact solicitAtInv_of_rsFields ((hwo s1 s' addr h).trans (drop_owed_na_now_rs hd).2) hsol
  | Install addr anyc pref val =>
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact hsol
    · unfold discovery.Link.install at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact hsol
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        have h1 : rsFields s1.nd = rsFields s.nd := by
          split at hs1
          · rw [ok.injEq] at hs1; rw [← hs1]
          · exact (drop_owed_na_now_rs hs1).2
        obtain ⟨s2, hwo2, h⟩ := bind_ok_elim h
        have h2 : rsFields s2.nd = rsFields s.nd := (hwo s1 s2 addr hwo2).trans h1
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq] at h; rw [← h]; exact solicitAtInv_of_rsFields h2 hsol
        · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
          have hsol3 : SolicitAtInv s3 := by
            split at hs3
            · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
              obtain ⟨i2, n, hdraw, hs3⟩ := bind_pair_ok_elim hs3
              have hdraw_en : n.enabled_at = now := by
                unfold nd.Nd.draw at hdraw
                obtain ⟨_, _, -, hdraw⟩ := bind_pair_ok_elim hdraw
                rw [ok.injEq, Prod.mk.injEq] at hdraw; rw [← hdraw.2]
              obtain ⟨delay, -, hs3⟩ := bind_ok_elim hs3
              obtain ⟨i3, hi3, hs3⟩ := bind_ok_elim hs3
              obtain ⟨i4, hi4, hs3⟩ := bind_ok_elim hs3
              have hsc := schedule_now_rs hs3
              have hi3_val : i3.val = min U64.max (now.val + delay.val) := by
                simp only [lift, ok.injEq] at hi3; subst hi3
                exact Library.u64_saturating_add_val now delay
              have hi4_val : i4.val = activeAt (now.val + delay.val) := by
                unfold discovery.active_at at hi4
                have hmax := u64_max_val; have hnat := u64_max_nat
                split at hi4
                · rename_i heq
                  obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
                    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
                  rw [hm1, ok.injEq] at hi4; subst hi4
                  have hi3_max : i3.val = U64.max := by rw [heq, hmax]
                  have hge : U64.max ≤ now.val + delay.val := by omega
                  unfold activeAt; have : (1#u64).val = 1 := rfl; omega
                · rename_i hne
                  rw [ok.injEq] at hi4; subst hi4
                  have hne_v : i3.val ≠ U64.max := fun e => hne (UScalar.eq_of_val_eq (by rw [e, hmax]))
                  have hlt : i3.val < U64.max := by have := i3.hBounds; simp [UScalarTy.numBits] at *; omega
                  unfold activeAt; omega
              have hrs3 : rsFields s3.nd = (0#u8, i4, now, delay, .Never) := by
                have h := hsc.2
                simpa [rsFields, hdraw_en] using h
              unfold rsFields at hrs3; simp only [Prod.mk.injEq] at hrs3
              obtain ⟨hs3_0, hs3_sa, hs3_ea, hs3_d, -⟩ := hrs3
              intro _
              left; refine ⟨hs3_0, ?_⟩
              rw [hs3_sa, hs3_ea, hs3_d]; exact hi4_val
            · rw [ok.injEq] at hs3; rw [← hs3]
              exact solicitAtInv_of_rsFields (by simpa [rsFields] using h2) hsol
          obtain ⟨own, s4, hno4, h⟩ := bind_pair_ok_elim h
          have h4 : rsFields s4.nd = rsFields s3.nd := hno s3 s4 own addr anyc hno4
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · obtain ⟨_, s5, how, h⟩ := bind_pair_ok_elim h
            rw [ok.injEq] at h; rw [← h]
            have h5 : rsFields s5.nd = rsFields s4.nd := by simpa [rsFields] using (owe_up_now_rs how).2
            exact solicitAtInv_of_rsFields (h5.trans h4) hsol3
          · rw [ok.injEq] at h; rw [← h]
            exact solicitAtInv_of_rsFields (by simpa [rsFields] using h4) hsol3

end LinkLayerTop

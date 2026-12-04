import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `write_nd_ready_preserves_solicitAtInv`. -/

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

theorem write_nd_ready_preserves_solicitAtInv {s s' : ArrayLink} {now : U64}
    {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready Mem s now out = ok (b, s', out'))
    (hsol : SolicitAtInv s) : SolicitAtInv s' := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨s1, _, hed, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    unfold discovery.Link.emit_dad at hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, _, -, hed⟩ := bind_pair_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, _, -, hed⟩ := bind_pair_ok_elim hed
    obtain ⟨_, _, -, hed⟩ := bind_pair_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    obtain ⟨_, -, hed⟩ := bind_ok_elim hed
    rw [ok.injEq, Prod.mk.injEq] at hed; rw [← hed.1]; exact hsol
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨s1, _, hen, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
      unfold discovery.Link.emit_ns at hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨⟨_, _, _⟩, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, _, -, hen⟩ := bind_pair_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      obtain ⟨_, -, hen⟩ := bind_ok_elim hen
      rw [ok.injEq, Prod.mk.injEq] at hen; rw [← hen.1]; exact hsol
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, _, her, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]
        unfold discovery.Link.emit_rs at her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨_, _, -, her⟩ := bind_pair_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        obtain ⟨i, hi, her⟩ := bind_ok_elim her
        have hi_val : i.val = s.nd.solicitations.val + 1 := by
          have h1 : (1#u8).val = 1 := rfl
          have hle : s.nd.solicitations.val + (1#u8).val ≤ U8.max := by
            by_contra hgt
            have hlt_s : s.nd.solicitations.val < 256 := by
              have hb := s.nd.solicitations.hBounds
              simp only [UScalar.size, UScalarTy.numBits] at hb; omega
            have hmax : U8.max = 255 := by
              simp [U8.max, U8.rMax, UScalar.max, UScalar.size, UScalarTy.numBits, U8.numBits]
            have hs255 : s.nd.solicitations = 255#u8 :=
              UScalar.eq_of_val_eq (by change s.nd.solicitations.val = 255; omega)
            rw [hs255] at hi
            have h255 : (255#u8 : U8) + 1#u8 = fail .integerOverflow := by
              change UScalar.add 255#u8 1#u8 = fail .integerOverflow
              simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.max, UScalar.size, UScalarTy.numBits]
            rw [h255] at hi; simp at hi
          obtain ⟨i', hi', hi'v⟩ := LinkStationSend.ok_of_spec (U8.add_spec hle)
          rw [hi, ok.injEq] at hi'; subst hi'; omega
        obtain ⟨_, i1, hi1, her⟩ := bind_pair_ok_elim her
        obtain ⟨_, -, her⟩ := bind_ok_elim her
        rw [ok.injEq, Prod.mk.injEq] at her; rw [← her.1]
        split at hi1
        · rename_i hlt3
          obtain ⟨i2, hi2, hi1⟩ := bind_ok_elim hi1
          obtain ⟨i3, hi3, hi1⟩ := bind_ok_elim hi1
          rw [ok.injEq, Prod.mk.injEq] at hi1
          have hi1_eq : i1 = i3 := hi1.2.symm
          have hi2_val : i2.val = min U64.max (now.val + 4000) := by
            simp only [lift, ok.injEq] at hi2; subst hi2
            have h4000 : nd.RTR_SOLICITATION_INTERVAL_MS.val = 4000 := by
              simp [nd.RTR_SOLICITATION_INTERVAL_MS]
            simpa [h4000] using u64_saturating_add_val now nd.RTR_SOLICITATION_INTERVAL_MS
          have hi3_val : i3.val = activeAt (now.val + 4000) := by
            unfold discovery.active_at at hi3
            have hmax := u64_max_val; have hnat := u64_max_nat
            split at hi3
            · rename_i heq
              obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
                (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
              rw [hm1, ok.injEq] at hi3; subst hi3
              have hi2_max : i2.val = U64.max := by rw [heq, hmax]
              unfold activeAt; have : (1#u64).val = 1 := rfl; omega
            · rename_i hne
              rw [ok.injEq] at hi3; subst hi3
              have hne_v : i2.val ≠ U64.max := fun e => hne (UScalar.eq_of_val_eq (by rw [e, hmax]))
              have hlt : i2.val < U64.max := by have := i2.hBounds; simp [UScalarTy.numBits] at *; omega
              unfold activeAt; omega
          have hlt3_nat : i.val < 3 := by
            have h3 : nd.MAX_RTR_SOLICITATIONS.val = 3 := by simp [nd.MAX_RTR_SOLICITATIONS]
            have : i.val < nd.MAX_RTR_SOLICITATIONS.val := hlt3
            omega
          intro _; right
          exact ⟨by dsimp only; omega, hlt3_nat, now, rfl, by dsimp only; rw [hi1_eq]; exact hi3_val⟩
        · rw [ok.injEq, Prod.mk.injEq] at hi1
          intro hc; exact absurd hi1.2.symm hc
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]; exact hsol

theorem arrive_preserves_solicitAtInv {s s' : ArrayLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (h : linkTakes.arrive s now below = ok (a, s'))
    (hmed : s.medium = .Ethernet) (hsol : SolicitAtInv s) :
    SolicitAtInv s' := by
  have hunheld_rs : ∀ (st st' : ArrayLink) (t : U64),
      Link.unheld Mem st t = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t hu
    unfold Link.unheld at hu
    obtain ⟨_, -, hu⟩ := bind_ok_elim hu
    split at hu <;> (rw [ok.injEq] at hu; rw [← hu])
  have hlearn_rs : ∀ (st st' : ArrayLink) (addr : U32) (lk : Std.Array U8 6#usize) (t : U64)
      (ins : Insert) (b : Bool),
      Link.learn Mem st addr lk t ins = ok (b, st') → rsFields st'.nd = rsFields st.nd := by
    intro st st' addr lk t ins b hl
    unfold Link.learn at hl
    obtain ⟨_, -, hl⟩ := bind_ok_elim hl
    split at hl
    · rw [ok.injEq, Prod.mk.injEq] at hl
      rw [← hl.2]
    · obtain ⟨_, -, hl⟩ := bind_ok_elim hl
      obtain ⟨_, -, hl⟩ := bind_ok_elim hl
      obtain ⟨_, -, hl⟩ := bind_ok_elim hl
      obtain ⟨_, -, hl⟩ := bind_ok_elim hl
      split at hl
      · obtain ⟨⟨_, _⟩, -, hl⟩ := bind_ok_elim hl
        obtain ⟨⟨_, _⟩, -, hl⟩ := bind_ok_elim hl
        obtain ⟨_, -, hl⟩ := bind_ok_elim hl
        split at hl
        · obtain ⟨st1, hun, hl⟩ := bind_ok_elim hl
          rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
          simpa [rsFields] using hunheld_rs _ _ _ hun
        · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
      · obtain ⟨_, -, hl⟩ := bind_ok_elim hl
        split at hl
        · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
        · obtain ⟨_, -, hl⟩ := bind_ok_elim hl
          obtain ⟨_, -, hl⟩ := bind_ok_elim hl
          split at hl
          · obtain ⟨st1, hun, hl⟩ := bind_ok_elim hl
            rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
            simpa [rsFields] using hunheld_rs _ _ _ hun
          · obtain ⟨⟨_, _⟩, -, hl⟩ := bind_ok_elim hl
            obtain ⟨_, -, hl⟩ := bind_ok_elim hl
            obtain ⟨_, -, hl⟩ := bind_ok_elim hl
            split at hl
            · obtain ⟨st1, hun, hl⟩ := bind_ok_elim hl
              rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
              simpa [rsFields] using hunheld_rs _ _ _ hun
            · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2]
  have harp_rs : ∀ (st st' : ArrayLink) (t : U64) (p : Slice U8),
      Link.arp Mem st t p = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t p ha
    unfold Link.arp at ha
    obtain ⟨r, -, ha⟩ := bind_ok_elim ha
    cases r with
    | Err _ => rw [ok.injEq] at ha; rw [← ha]
    | Ok _ =>
      dsimp only at ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      split at ha
      · rw [ok.injEq] at ha; rw [← ha]
      · split at ha
        · rw [ok.injEq] at ha; rw [← ha]
        · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          split at ha
          · rw [ok.injEq] at ha; rw [← ha]
          · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
            split at ha
            · rw [ok.injEq] at ha; rw [← ha]
            · obtain ⟨_, s1, hl1, ha⟩ := bind_pair_ok_elim ha
              have h1 := hlearn_rs st s1 _ _ _ _ _ hl1
              obtain ⟨_, -, ha⟩ := bind_ok_elim ha
              split at ha
              · obtain ⟨s3, hs3, ha⟩ := bind_ok_elim ha
                have h3 : rsFields s3.nd = rsFields s1.nd := by
                  split at hs3
                  · rw [ok.injEq] at hs3; rw [← hs3]
                  · obtain ⟨_, s4, hl4, hs3⟩ := bind_pair_ok_elim hs3
                    rw [ok.injEq] at hs3; rw [← hs3]; exact hlearn_rs s1 s4 _ _ _ _ _ hl4
                obtain ⟨_, -, ha⟩ := bind_ok_elim ha
                split at ha
                · obtain ⟨_, s4, how, ha⟩ := bind_pair_ok_elim ha
                  rw [ok.injEq] at ha; rw [← ha]
                  exact (owe_now_rs how).2.trans (h3.trans h1)
                · rw [ok.injEq] at ha; rw [← ha]; exact h3.trans h1
              · rw [ok.injEq] at ha; rw [← ha]; exact h1
  have hfd_rs : ∀ (st st' : ArrayLink) (at' : Usize),
      discovery.Link.found_duplicate Mem st at' = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' at' hfd
    unfold discovery.Link.found_duplicate at hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨⟨_, _⟩, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, -, hfd⟩ := bind_ok_elim hfd
    obtain ⟨_, st1, how, hfd⟩ := bind_pair_ok_elim hfd
    rw [ok.injEq] at hfd; rw [← hfd]
    simpa [rsFields] using (owe_up_now_rs how).2
  have hsol_step : ∀ (st st' : ArrayLink) (t : U64) (env : ndwire.Envelope) (tgt : U128)
      (slla : Option (Std.Array U8 6#usize)),
      discovery.Link.solicited Mem st t env tgt slla = ok st' →
      SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t env tgt slla hs hso
    unfold discovery.Link.solicited at hs
    obtain ⟨_, -, hs⟩ := bind_ok_elim hs
    split at hs
    · rw [ok.injEq] at hs; rw [← hs]; exact hso
    · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
      obtain ⟨_, -, hs⟩ := bind_ok_elim hs
      obtain ⟨_, _, -, hs⟩ := bind_pair_ok_elim hs
      split at hs
      · obtain ⟨_, _, -, hs⟩ := bind_pair_ok_elim hs
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_ok_elim hs
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_ok_elim hs
        obtain ⟨_, -, hs⟩ := bind_ok_elim hs
        split at hs
        · exact solicitAtInv_of_rsFields (by simpa [rsFields] using hfd_rs _ _ _ hs) hso
        · rw [ok.injEq] at hs; rw [← hs]; exact hso
      · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
        split at hs
        · have replacedFields : ∀ (base admitted : ArrayLink) (learned : Option nd.Entry) (ready : Bool),
              discovery.Link.replace_pending_reply Mem base env.source learned = ok (ready, admitted) →
              rsFields admitted.nd = rsFields base.nd := by
            intro base admitted learned ready replaced
            have unchanged (same : ok (false, base) = ok (ready, admitted)) :
                rsFields admitted.nd = rsFields base.nd := by
              rw [ok.injEq, Prod.mk.injEq] at same
              rw [← same.2]
            have popped (run : (do
                let pruned ← discovery.Link.drop_oldest_unresolved Mem base env.source
                let owed ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref pruned.owed
                ok (pruned.owed_len < Slice.len owed, pruned)) = ok (ready, admitted)) :
                rsFields admitted.nd = rsFields base.nd := by
              obtain ⟨pruned, removed, run⟩ := bind_ok_elim run
              obtain ⟨_, -, run⟩ := bind_ok_elim run
              rw [ok.injEq, Prod.mk.injEq] at run
              rw [← run.2]
              exact (drop_oldest_unresolved_now_rs removed).2
            unfold discovery.Link.replace_pending_reply at replaced
            split at replaced
            · exact unchanged replaced
            · split at replaced
              · exact popped replaced
              · obtain ⟨_, -, replaced⟩ := bind_ok_elim replaced
                obtain ⟨_, -, replaced⟩ := bind_ok_elim replaced
                split at replaced
                · exact popped replaced
                · obtain ⟨_, -, replaced⟩ := bind_ok_elim replaced
                  split at replaced
                  · exact unchanged replaced
                  · obtain ⟨_, -, replaced⟩ := bind_ok_elim replaced
                    split at replaced
                    · exact unchanged replaced
                    · exact popped replaced
          have oweFields : ∀ (base after : ArrayLink) (out : ndwire.NdOut) (wrote : Bool),
              discovery.Link.owe_nd Mem base out = ok (wrote, after) →
              rsFields after.nd = rsFields base.nd := by
            intro base after out wrote run
            unfold discovery.Link.owe_nd at run
            obtain ⟨_, -, run⟩ := bind_ok_elim run
            split at run
            · exact (owe_now_rs run).2
            · rw [ok.injEq, Prod.mk.injEq] at run
              rw [← run.2]
          have appended : ∀ (base : ArrayLink) (out : ndwire.NdOut),
              SolicitAtInv base →
              (do let (_, updated) ← discovery.Link.owe_nd Mem base out; ok updated) = ok st' →
              SolicitAtInv st' := by
            intro base out solicit run
            obtain ⟨_, after, wrote, run⟩ := bind_pair_ok_elim run
            rw [← ok.injEq.mp run]
            exact solicitAtInv_of_rsFields (oweFields base after out _ wrote) solicit
          have reclaimFields : ∀ (base after : ArrayLink) (t : U64) (ready : Bool),
              discovery.Link.reclaim_unready_owed Mem base t = ok (ready, after) →
              rsFields after.nd = rsFields base.nd := by
            intro base after t ready run
            unfold discovery.Link.reclaim_unready_owed at run
            obtain ⟨_, -, run⟩ := bind_ok_elim run
            dsimp only at run
            split at run
            · rw [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]
            · obtain ⟨_, -, run⟩ := bind_ok_elim run
              split at run
              · rw [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]
              · split at run
                · obtain ⟨_, -, run⟩ := bind_ok_elim run
                  split at run
                  · rw [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]
                  · obtain ⟨_, popped, hpop, run⟩ := bind_pair_ok_elim run
                    rw [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]
                    exact (pop_owed_now_rs hpop).2
                · obtain ⟨_, popped, hpop, run⟩ := bind_pair_ok_elim run
                  rw [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]
                  exact (pop_owed_now_rs hpop).2
          obtain ⟨o_adm, base, hadm, hs⟩ := bind_pair_ok_elim hs
          have baseInv : SolicitAtInv base := by
            unfold discovery.Link.admit_solicited at hadm
            obtain ⟨_, -, hadm⟩ := bind_ok_elim hadm
            dsimp only at hadm
            obtain ⟨st1, hst1, hadm⟩ := bind_ok_elim hadm
            have hso1 : SolicitAtInv st1 := by
              split at hst1
              · exact (prune_owed_now_solicit hst1).2 hso
              · rw [ok.injEq] at hst1; rw [← hst1]; exact hso
            obtain ⟨_, -, hadm⟩ := bind_ok_elim hadm
            obtain ⟨_, -, hadm⟩ := bind_ok_elim hadm
            obtain ⟨owed1, -, hadm⟩ := bind_ok_elim hadm
            by_cases hfull : st1.owed_len = owed1.len
            · rw [ite_eq_left hfull] at hadm
              obtain ⟨b_rep, st2, hrep, hadm⟩ := bind_pair_ok_elim hadm
              have hso2 := solicitAtInv_of_rsFields (replacedFields st1 st2 _ b_rep hrep) hso1
              split at hadm
              · rw [ok.injEq, Prod.mk.injEq] at hadm; rw [← hadm.2]; exact hso2
              · obtain ⟨b_rec, st3, hrec, hadm⟩ := bind_pair_ok_elim hadm
                have hso3 := solicitAtInv_of_rsFields (reclaimFields st2 st3 t b_rec hrec) hso2
                split at hadm <;> (rw [ok.injEq, Prod.mk.injEq] at hadm; rw [← hadm.2]; exact hso3)
            · rw [ite_eq_right hfull, ok.injEq, Prod.mk.injEq] at hadm; rw [← hadm.2]; exact hso1
          cases o_adm with
          | none =>
            rw [← ok.injEq.mp hs]
            exact baseInv
          | some p =>
            rcases p with ⟨full, after1⟩
            obtain ⟨s1, applied, hs⟩ := bind_ok_elim hs
            have hso1 : SolicitAtInv s1 := solicitAtInv_of_rsFields (apply6_now_rs applied).2 baseInv
            obtain ⟨reply, -, hs⟩ := bind_ok_elim hs
            obtain ⟨⟨chosen, _, _⟩, selected, hs⟩ := bind_ok_elim hs
            have chosenInv : SolicitAtInv chosen := by
              split at selected
              · obtain ⟨_, -, selected⟩ := bind_ok_elim selected
                rw [ok.injEq, Prod.mk.injEq] at selected
                rw [← selected.1]
                exact hso1
              · obtain ⟨hardware, -, selected⟩ := bind_ok_elim selected
                cases hardware with
                | some _ =>
                  rw [ok.injEq, Prod.mk.injEq] at selected
                  rw [← selected.1]
                  exact hso1
                | none =>
                  obtain ⟨pruned, dropping, selected⟩ := bind_ok_elim selected
                  have keep : SolicitAtInv pruned := by
                    split at dropping
                    · exact (ok.injEq.mp dropping) ▸ hso1
                    · exact solicitAtInv_of_rsFields (drop_oldest_unresolved_now_rs dropping).2 hso1
                  obtain ⟨resolved, resolving, selected⟩ := bind_ok_elim selected
                  rw [ok.injEq, Prod.mk.injEq] at selected
                  rw [← selected.1]
                  exact (resolve6_now_solicit resolving).2 keep
            simp only [uncurry_apply_pair] at hs
            obtain ⟨_, -, hs⟩ := bind_ok_elim hs
            split at hs <;> exact appended chosen _ chosenInv hs
        · rw [ok.injEq] at hs; rw [← hs]; exact hso
  have hadv_step : ∀ (st st' : ArrayLink) (t : U64) (tgt : U128) (fl : Bool × Bool × Bool)
      (tlla : Option (Std.Array U8 6#usize)),
      discovery.Link.advertised Mem st t tgt fl tlla = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t tgt fl tlla ha
    unfold discovery.Link.advertised at ha
    obtain ⟨_, -, ha⟩ := bind_ok_elim ha
    split at ha
    · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
      split at ha
      · exact hfd_rs st st' _ ha
      · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
        split at ha
        · rw [ok.injEq] at ha; rw [← ha]
        · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
          obtain ⟨_, -, ha⟩ := bind_ok_elim ha
          exact (apply6_now_rs ha).2
    · obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      obtain ⟨_, _, -, ha⟩ := bind_pair_ok_elim ha
      obtain ⟨_, -, ha⟩ := bind_ok_elim ha
      exact (apply6_now_rs ha).2
  have hred_step : ∀ (st st' : ArrayLink) (t : U64) (tgt dst : U128)
      (tlla : Option (Std.Array U8 6#usize)),
      discovery.Link.redirected Mem st t tgt dst tlla = ok st' → rsFields st'.nd = rsFields st.nd := by
    intro st st' t tgt dst tlla hr
    unfold discovery.Link.redirected at hr
    obtain ⟨_, -, hr⟩ := bind_ok_elim hr
    obtain ⟨_, -, hr⟩ := bind_ok_elim hr
    obtain ⟨s1, ha1, hr⟩ := bind_ok_elim hr
    obtain ⟨n2, hsd, hr⟩ := bind_ok_elim hr
    rw [ok.injEq] at hr; rw [← hr]
    exact (set_dest_rs hsd).trans (apply6_now_rs ha1).2
  have hra_step : ∀ (st st' : ArrayLink) (t : U64) (env : ndwire.Envelope) (rd : ndwire.Read),
      discovery.Link.router_advertised Mem st t env rd = ok st' →
      SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t env rd hra hso
    unfold discovery.Link.router_advertised at hra
    cases hrh : rd.header with
    | RouterSolicitation | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
      rw [hrh] at hra; rw [ok.injEq] at hra; rw [← hra]; exact hso
    | RouterAdvertisement _ _ _ router_lifetime _ _ =>
      rw [hrh] at hra
      dsimp only at hra
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨s1, ha1, hra⟩ := bind_ok_elim hra
      have hso1 : SolicitAtInv s1 := solicitAtInv_of_rsFields (apply6_now_rs ha1).2 hso
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨p22, hp22, hra⟩ := bind_ok_elim hra
      rcases p22 with ⟨_, _, _, _, _, _, _, _, _, _, _, i8, i9, _, _, _, _, i12, i13, w, _, _⟩
      have hp22_rs : (i8, i9, i12, i13, w) = rsFields s1.nd := by
        split at hp22
        · obtain ⟨_, n, hsr, hp22⟩ := bind_pair_ok_elim hp22
          have hsr_rs : rsFields n = rsFields s1.nd := by
            unfold nd.Nd.sample_reachable at hsr
            obtain ⟨_, _, -, hsr⟩ := bind_pair_ok_elim hsr
            rw [ok.injEq, Prod.mk.injEq] at hsr; rw [← hsr.2]; rfl
          have h := ok.injEq.mp hp22
          have h1 : (i8, i9, i12, i13, w) = rsFields n := by
            rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, rfl, rfl, -, -, -, -, rfl, rfl, rfl, -, -⟩; rfl
          exact h1.trans hsr_rs
        · have h := ok.injEq.mp hp22
          rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, rfl, rfl, -, -, -, -, rfl, rfl, rfl, -, -⟩; rfl
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨_, -, hra⟩ := bind_ok_elim hra
      obtain ⟨s2, hs2, hra⟩ := bind_ok_elim hra
      have h2_rs : rsFields s2.nd = rsFields s1.nd := by
        split at hs2
        · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
          obtain ⟨_, s3, how, hs2⟩ := bind_pair_ok_elim hs2
          rw [ok.injEq] at hs2; rw [← hs2]
          exact (owe_up_now_rs how).2.trans hp22_rs
        · rw [ok.injEq] at hs2; rw [← hs2]; exact hp22_rs
      obtain ⟨s3, hrl, hra⟩ := bind_ok_elim hra
      have h3_rs : rsFields s3.nd = rsFields s2.nd := by
        unfold discovery.Link.router_lifetime at hrl
        obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        split at hrl
        · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          split at hrl
          · obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
            obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
            obtain ⟨n1, hd1, hrl⟩ := bind_ok_elim hrl
            obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
            rw [ok.injEq] at hrl; rw [← hrl]
            exact by simpa [rsFields] using drop_router_rs hd1
          · rw [ok.injEq] at hrl; rw [← hrl]
        · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨n, _, hn, hrl⟩ := bind_pair_ok_elim hrl
          have hn_rs : rsFields n = rsFields s2.nd := by
            split at hn
            · obtain ⟨_, -, hn⟩ := bind_ok_elim hn
              obtain ⟨_, -, hn⟩ := bind_ok_elim hn
              obtain ⟨_, -, hn⟩ := bind_ok_elim hn
              obtain ⟨n1, hn1, hn⟩ := bind_ok_elim hn
              have h1 : rsFields n1 = rsFields s2.nd := by
                split at hn1
                · exact drop_router_rs hn1
                · rw [ok.injEq] at hn1; rw [← hn1]
              obtain ⟨_, -, hn⟩ := bind_ok_elim hn
              rw [ok.injEq, Prod.mk.injEq] at hn; rw [← hn.1]; exact h1
            · rw [ok.injEq, Prod.mk.injEq] at hn; rw [← hn.1]
          obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
          obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
          have hsc : rsFields s3.nd = rsFields n := by simpa [rsFields] using (schedule_now_rs hrl).2
          exact hsc.trans hn_rs
      obtain ⟨s4, hs4, hra⟩ := bind_ok_elim hra
      have hso4 : SolicitAtInv s4 := by
        split at hs4
        · rw [ok.injEq] at hs4; rw [← hs4]
          intro hc; exact absurd rfl hc
        · rw [ok.injEq] at hs4; rw [← hs4]
          exact solicitAtInv_of_rsFields (h3_rs.trans h2_rs) hso1
      split at hra
      · obtain ⟨s5, href, hra⟩ := bind_ok_elim hra
        obtain ⟨_, -, hra⟩ := bind_ok_elim hra
        rw [ok.injEq] at hra; rw [← hra]
        have href_rs : rsFields s5.nd = rsFields s4.nd := by
          unfold discovery.Link.refresh_deadlines at href
          obtain ⟨_, -, href⟩ := bind_ok_elim href
          obtain ⟨_, -, href⟩ := bind_ok_elim href
          obtain ⟨_, -, href⟩ := bind_ok_elim href
          rw [ok.injEq] at href; rw [← href]; rfl
        exact solicitAtInv_of_rsFields href_rs hso4
      · rw [ok.injEq] at hra; rw [← hra]; exact hso4
  have hdisc_step : ∀ (st st' : ArrayLink) (t : U64) (fr : Std.Array U8 6#usize) (p : Slice U8) (b : Bool),
      discovery.Link.discovery Mem st t fr p = ok (b, st') → SolicitAtInv st → SolicitAtInv st' := by
    intro st st' t fr p b hd hso
    have hread_branch : ∀ (st0 : ArrayLink) (env : ndwire.Envelope),
        SolicitAtInv st0 →
        (do
          let b0 ← nd.Nd.listens Mem st0.nd env.destination
          let b1 ← nd.is_multicast env.source
          if ((¬ b0) || (env.source = 1#u128)) || b1 then ok (true, st0)
          else do
            let s4 ← nd.Nd.owned Mem st0.nd
            let s5 ← lift (Array.to_slice st0.nd.dests)
            let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref st0.nd.cache
            let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref st0.nd.routers
            let o1 ← ndwire.read p env s4 s5 s6 s7
            match o1 with
            | none => ok (true, st0)
            | some read => do
              let st4 ← if st0.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem st0 t else ok st0
              match read.header with
              | .RouterSolicitation => ok (true, st4)
              | .RouterAdvertisement _ _ _ _ _ _ => do let st5 ← discovery.Link.router_advertised Mem st4 t env read; ok (true, st5)
              | .NeighborSolicitation target => do let st5 ← discovery.Link.solicited Mem st4 t env target read.slla; ok (true, st5)
              | .NeighborAdvertisement router solicited overrides target => do let st5 ← discovery.Link.advertised Mem st4 t target (router, solicited, overrides) read.tlla; ok (true, st5)
              | .Redirect target destination => do let st5 ← discovery.Link.redirected Mem st4 t target destination read.tlla; ok (true, st5)) = ok (b, st') →
        SolicitAtInv st' := by
      intro st0 env hso0 hrb
      obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
      obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
      split at hrb
      · rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso0
      · obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨_, -, hrb⟩ := bind_ok_elim hrb
        obtain ⟨o1, -, hrb⟩ := bind_ok_elim hrb
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso0
        | some rd =>
          dsimp only at hrb
          obtain ⟨st4, hst4, hrb⟩ := bind_ok_elim hrb
          have hso4 : SolicitAtInv st4 := by
            split at hst4
            · exact solicitAtInv_of_rsFields (expire_anycast_owed_now_rs hst4).2 hso0
            · rw [ok.injEq] at hst4; rw [← hst4]; exact hso0
          cases hh : rd.header with
          | RouterSolicitation => rw [hh] at hrb; rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hso4
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hra_step st4 st5 t env rd h5 hso4
          | NeighborSolicitation target =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]; exact hsol_step st4 st5 t env target rd.slla h5 hso4
          | NeighborAdvertisement router solicited overrides target =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]
            exact solicitAtInv_of_rsFields (hadv_step st4 st5 t target (router, solicited, overrides) rd.tlla h5) hso4
          | Redirect target destination =>
            rw [hh] at hrb; obtain ⟨st5, h5, hrb⟩ := bind_ok_elim hrb
            rw [ok.injEq, Prod.mk.injEq] at hrb; rw [← hrb.2]
            exact solicitAtInv_of_rsFields (hred_step st4 st5 t target destination rd.tlla h5) hso4
    unfold discovery.Link.discovery at hd
    obtain ⟨o, -, hd⟩ := bind_ok_elim hd
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hso
    | some env =>
      dsimp only at hd
      obtain ⟨after, timed, hd⟩ := bind_ok_elim hd
      have solicit : SolicitAtInv after := by
        split at timed
        · exact (timers_now_solicit timed).2 hso
        · rw [← ok.injEq.mp timed]
          exact hso
      exact hread_branch after env solicit hd
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = ok (a, s') at h
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  rw [hmed, call_time_eq, Std.bind_ok] at h
  have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth] at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  rw [advance_spec, callNow_callNow, ok.injEq] at hadv
  have hso1 : SolicitAtInv s1 := by rw [← hadv]; exact hsol
  obtain ⟨r, -, h⟩ := bind_ok_elim h
  cases r with
  | Err _ => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
  | Ok frame =>
    dsimp only at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
    · cases hpay : frame.payload with
      | Llc _ => rw [hpay] at h; rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
      | Typed kind span =>
        rw [hpay] at h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        unfold Link.client at h
        obtain ⟨own, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
        obtain ⟨o, -, h⟩ := bind_ok_elim h
        cases o with
        | none =>
          dsimp only at h
          split at h
          · obtain ⟨s2, haf, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            unfold Link.arp_frame at haf
            obtain ⟨_, -, haf⟩ := bind_ok_elim haf
            obtain ⟨s2a, hs2a, haf⟩ := bind_ok_elim haf
            have hso2a : SolicitAtInv s2a := by
              split at hs2a
              · obtain ⟨s_t, hs_t, hs2a⟩ := bind_ok_elim hs2a
                have hsot : SolicitAtInv s_t := by
                  split at hs_t
                  · exact (timers_now_solicit hs_t).2 hso1
                  · rw [ok.injEq] at hs_t; rw [← hs_t]; exact hso1
                split at hs2a
                · exact (prune_owed_now_solicit hs2a).2 hsot
                · rw [ok.injEq] at hs2a; rw [← hs2a]; exact hsot
              · rw [ok.injEq] at hs2a; rw [← hs2a]; exact hso1
            obtain ⟨b_rec, s2b, hrec, haf⟩ := bind_pair_ok_elim haf
            have hso2b : SolicitAtInv s2b := by
              unfold discovery.Link.reclaim_unready_owed at hrec
              obtain ⟨_, -, hrec⟩ := bind_ok_elim hrec
              dsimp only at hrec
              split at hrec
              · rw [ok.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2]; exact hso2a
              · obtain ⟨_, -, hrec⟩ := bind_ok_elim hrec
                split at hrec
                · rw [ok.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2]; exact hso2a
                · split at hrec
                  · obtain ⟨_, -, hrec⟩ := bind_ok_elim hrec
                    split at hrec
                    · rw [ok.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2]; exact hso2a
                    · obtain ⟨_, popped, hpop, hrec⟩ := bind_pair_ok_elim hrec
                      rw [ok.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2]
                      exact solicitAtInv_of_rsFields (pop_owed_now_rs hpop).2 hso2a
                  · obtain ⟨_, popped, hpop, hrec⟩ := bind_pair_ok_elim hrec
                    rw [ok.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2]
                    exact solicitAtInv_of_rsFields (pop_owed_now_rs hpop).2 hso2a
            split at haf
            · exact solicitAtInv_of_rsFields (harp_rs s2b s2 _ _ haf) hso2b
            · rw [ok.injEq] at haf; rw [← haf]; exact hso2b
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
        | some inp =>
          dsimp only at h
          split at h
          · obtain ⟨b, s2, hdisc, h⟩ := bind_pair_ok_elim h
            split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hdisc_step s1 s2 _ _ _ b hdisc hso1)
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1

private theorem arp_queue_up_now_eq {s after : ArrayLink} {item : fictionet_layer_link.OwedUp}
    {limit : Usize} {accepted : Bool} (read : Link.queue_up Mem s item limit = ok (accepted, after)) :
    after.now = s.now := by
  unfold Link.queue_up at read
  split at read
  · obtain ⟨_, _, read⟩ := bind_ok_elim read
    obtain ⟨_, _, read⟩ := bind_ok_elim read
    obtain ⟨_, _, read⟩ := bind_ok_elim read
    obtain ⟨_, _, read⟩ := bind_ok_elim read
    obtain ⟨_, _, read⟩ := bind_ok_elim read
    rw [ok.injEq, Prod.mk.injEq] at read
    rw [← read.2]
  · rw [ok.injEq, Prod.mk.injEq] at read
    rw [← read.2]

private theorem arp_failure_scan_now_eq {s after : ArrayLink} {now : U64}
    (read : Link.fail_due_arp Mem s now = ok after) : after.now = s.now := by
  have clock : ∀ fuel (cursor : Usize) (before final : ArrayLink), cursor.val ≤ 8 →
      8 - cursor.val = fuel →
      Link.fail_due_arp_loop Mem before now cursor = ok final → final.now = before.now := by
    intro fuel
    induction fuel with
    | zero =>
      intro cursor before final within exactFuel run
      have last : cursor = 8#usize := UScalar.eq_of_val_eq (by change cursor.val = 8; omega)
      rw [Link.fail_due_arp_loop.eq_1, neighbours_len_eq, Std.bind_ok, last] at run
      simp only [lt_irrefl, ↓reduceIte, ok.injEq] at run
      rw [← run]
    | succ fuel ih =>
      intro cursor before final within exactFuel run
      have inside : cursor.val < 8 := by omega
      have inside' : cursor < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, neighbours_len_eq, Std.bind_ok, ite_eq_left inside'] at run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨nextState, update, run⟩ := bind_ok_elim run
      have time : nextState.now = before.now := by
        split at update
        · split at update
          · obtain ⟨_, _, update⟩ := bind_ok_elim update
            split at update
            · obtain ⟨_, _, update⟩ := bind_ok_elim update
              obtain ⟨accepted, queued, pushed, update⟩ := bind_pair_ok_elim update
              have queuedClock := arp_queue_up_now_eq pushed
              split at update
              · obtain ⟨_, _, _, update⟩ := bind_pair_ok_elim update
                obtain ⟨_, _, _, update⟩ := bind_pair_ok_elim update
                obtain ⟨_, _, update⟩ := bind_ok_elim update
                rw [ok.injEq] at update
                rw [← update]
                exact queuedClock
              · rw [ok.injEq] at update
                rwa [← update]
            · rw [ok.injEq] at update
              rw [← update]
          · rw [ok.injEq] at update
            rw [← update]
        · rw [ok.injEq] at update
          rw [← update]
      obtain ⟨next, nextRead, remaining⟩ := bind_ok_elim run
      obtain ⟨increment, exactRead, value⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [nextRead, ok.injEq] at exactRead
      subst increment
      have pos : next.val = cursor.val + 1 := by simpa using value
      exact (ih next nextState final (by omega) (by omega) remaining).trans time
  exact clock 8 0#usize s after (by decide) (by decide) read

theorem request_header_now_eq {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.request_header Mem s = ok (o, s')) : s'.now = s.now := by
  unfold Link.request_header at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · obtain ⟨scanned, run, h⟩ := bind_ok_elim h
    have time := arp_failure_scan_now_eq run
    suffices s'.now = scanned.now from this.trans time
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

end LinkLayerTop

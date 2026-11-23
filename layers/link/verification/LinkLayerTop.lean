import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkStationSend
import LinkNdHostRfc
import LinkRfc
import RfcFormLinkCalls
import LayerRfc

/-! # Top-level RFC refinement proof for `Link<Arrays>`

Wires `LinkLayerState`, `LinkLayerArp`, and the sibling ND/progress/Ethernet modules
(`TopDeps`) into the full `Machines.Calls.MeetsRfc` and `Machines.Calls.RefinesRfc`
proofs for `Link<Arrays>` against `_root_.Link.Calls.rfc`.

All top-level theorem statements (`link_meets_rfc_of_deps`, `link_refines_rfc_of_deps`)
use `local macro`s expanding exclusively to generated Aeneas translation constants,
RFC spec constants, `core/verification` forms, Aeneas stdlib, and Lean core — satisfying
`#rfc_acceptance` Rule 2 with zero constants from `layers/link/verification/`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-! ## Section 1: `#rfc_acceptance`-clean `local macro`s and bridge lemmas -/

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
        | .refusal _ => False))

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun s q => match q with
        | .Address4 (.Install a) =>
            (∃ i < s.addresses_len.val, s.addresses.val[i]? = some a) ∨ s.addresses_len.val < 4
        | .Address4 (.Withdraw _) => True
        | .Address (.Install address anycast preferred valid) =>
            address ≠ 0#u128 ∧
            address ≠ 1#u128 ∧
            address.val / 2 ^ 120 ≠ 0xff ∧
            preferred = none ∧ valid = none ∧
            ((∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map fictionet_layer_link.nd.Own.address = some address) ∨
              s.nd.own_len.val < 4) ∧
            ((s.nd.dad_transmits = 0#u8 ∨ anycast = true) → s.owed_up_len.val < 16)
        | .Address (.Withdraw _) => True
        | .Confirm _ => True
        | .Report _ => True
        | .Parameters => True))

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
      1000)

local macro "validCfg!" config:term:max : term =>
  `(($config).addresses.val ≤ 4 ∧ ($config).neighbours.val ≤ 8 ∧ ($config).addresses6.val ≤ 4 ∧
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).owed.val ≤ 8)

theorem linkTakes_macro_eq : linkTakes! = linkTakes := rfl

theorem linkApi_macro_eq : linkApi! = linkApi := rfl

theorem linkCfg_macro_eq (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf! address) = false) (reachable : Nat) :
    linkCfg! address individual reachable = linkCfg address individual reachable := rfl

theorem linkReading_macro_eq : linkReading! = linkReading := by
  unfold linkReading
  congr 1
  · funext _ a
    cases a with
    | unit _ _ | request _ | refusal _ => rfl
    | call q =>
      cases q with
      | Address4 r => cases r <;> rfl
      | Address r => cases r <;> rfl
      | Confirm _ | Report _ | Parameters => rfl
  · funext t u
    cases t with
    | record x =>
      cases x with
      | Packet i =>
        cases i with
        | Ipv4 _ c => cases c <;> rfl
        | Ipv6 _ _ | Failure _ => rfl
      | Address r => cases r <;> rfl
      | Parameters _ | Unreachable _ => rfl
    | answer a => cases a <;> rfl
    | never _ => rfl

/-- When `config` exceeds the fixed `Arrays` arena capacities, `Link.new` returns `ok none`. -/
theorem new_refines_none (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64)
    (hbad : ¬ validCfg! config) :
    fictionet_layer_link.Link.new Mem config arenas .Ethernet address seed = ok none := by
  have halo : ∀ x : Usize, ∃ y, memory.at_least_one x = ok y ∧
      (x.val = 0 → y.val = 1) ∧ (x.val ≠ 0 → y = x) := by
    intro x
    unfold memory.at_least_one
    split
    · rename_i h
      exact ⟨1#usize, rfl, fun _ => rfl, fun hne => absurd (by rw [h]; rfl) hne⟩
    · rename_i h
      exact ⟨x, rfl, fun h0 => absurd (UScalar.eq_of_val_eq h0) h, fun _ => rfl⟩
  obtain ⟨n1, hn1, hn1_0, hn1_ne⟩ := halo config.neighbours
  obtain ⟨n2, hn2, hn2_0, hn2_ne⟩ := halo config.neighbours6
  obtain ⟨n3, hn3, hn3_0, hn3_ne⟩ := halo config.routers6
  obtain ⟨n4, hn4, hn4_0, hn4_ne⟩ := halo config.owed
  have hlay : memory.layout config = ok ⟨config.addresses, n1, config.addresses6, n2, n3, n4⟩ := by
    unfold memory.layout
    simp only [hn1, hn2, hn3, hn4, bind_tc_ok, Std.bind_ok]
  have hge : ∀ (x y : Usize) (b : Nat), (x.val = 0 → y.val = 1) → (x.val ≠ 0 → y = x) →
      1 ≤ b → (y.val ≤ b ↔ x.val ≤ b) := by
    intro x y b h0 hne hb
    by_cases hx : x.val = 0
    · rw [h0 hx, hx]; omega
    · rw [hne hx]
  have hbad_l : ¬ (config.addresses.val ≤ 4 ∧ n1.val ≤ 8 ∧ config.addresses6.val ≤ 4 ∧
      n2.val ≤ 8 ∧ n3.val ≤ 2 ∧ n4.val ≤ 8) := by
    intro h
    apply hbad
    exact ⟨h.1, (hge _ _ 8 hn1_0 hn1_ne (by omega)).mp h.2.1, h.2.2.1,
      (hge _ _ 8 hn2_0 hn2_ne (by omega)).mp h.2.2.2.1,
      (hge _ _ 2 hn3_0 hn3_ne (by omega)).mp h.2.2.2.2.1,
      (hge _ _ 8 hn4_0 hn4_ne (by omega)).mp h.2.2.2.2.2⟩
  have hfit_false : memory.Arenas.fit Mem arenas
      ⟨config.addresses, n1, config.addresses6, n2, n3, n4⟩ = ok false := by
    unfold memory.Arenas.fit
    simp only [mem_addrs_ref, mem_nb_ref, mem_own_ref, mem_cache_ref, mem_routers_ref, mem_owed_ref,
      array_as_ref_eq, bind_tc_ok, Std.bind_ok, Array.val_to_slice,
      arenas.addresses.property, arenas.neighbours.property, arenas.own.property,
      arenas.neighbours6.property, arenas.routers6.property, arenas.owed.property]
    by_cases h1 : 4 < config.addresses.val
    · simp [h1]
    · by_cases h2 : 8 < n1.val
      · simp [h1, h2]
      · by_cases h3 : 4 < config.addresses6.val
        · simp [h1, h2, h3]
        · by_cases h4 : 8 < n2.val
          · simp [h1, h2, h3, h4]
          · by_cases h5 : 2 < n3.val
            · simp [h1, h2, h3, h4, h5]
            · have h6 : ¬ n4.val ≤ 8 := fun hle =>
                hbad_l ⟨by omega, by omega, by omega, by omega, by omega, hle⟩
              simp [h1, h2, h3, h4, h5, h6]
  unfold fictionet_layer_link.Link.new
  simp only [hlay, hfit_false, bind_tc_ok, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 2: Core `Runs`, `Kept`, `Clock`, `CleanAt`, `TopExtra`, and `TopRel` lemmas -/

/-- Exact clock tracking for `Station.Step`. -/
theorem station_step_clock {sc : _root_.Link.Station.Config}
    {arp arp' : _root_.Link.Station.State} {se : _root_.Link.Station.Ev}
    (hs : _root_.Link.Station.Step sc arp se arp') :
    match (_root_.Link.Station.rfc sc).time se with
    | none => arp'.clock = arp.clock
    | some t => arp.clock ≤ t ∧ arp'.clock = t := by
  cases se with
  | bad _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arp _ _ t _ _ =>
    obtain ⟨-, -, -, -, hle, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | reply _ _ => obtain ⟨_, _, -, -, rfl⟩ := hs; rfl
  | send _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | request t _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | flush t _ _ =>
    obtain ⟨hle, -, -, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | taken => subst hs; rfl

/-- Exact clock tracking for one `Link.Calls.Step`. -/
theorem step_clock {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hs : _root_.Link.Calls.Step c q e q') :
    match (_root_.Link.Calls.rfc c).time e with
    | none => q'.arp.clock = q.arp.clock
    | some t => q.arp.clock ≤ t ∧ q'.arp.clock = t := by
  cases e with
  | station se =>
    obtain ⟨arp', m, hst, -, rfl, -⟩ := hs
    have hc := station_step_clock hst
    cases se <;> exact hc
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | tick t => obtain ⟨hle, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nd _ _ t _ _ out _ =>
    obtain ⟨hle, -, -, -, _, -, hrest⟩ := hs
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    obtain ⟨hle, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dropUnresolvedNa t _ =>
    obtain ⟨hle, -, _, _, _, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | expireUnresolvedAnycastNa t _ =>
    obtain ⟨hle, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | ns t _ _ _ _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nsUnsendable t _ _ =>
    obtain ⟨hle, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadNs t _ _ _ _ _ _ =>
    obtain ⟨hle, -, _, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadEnd t _ =>
    obtain ⟨hle, _, -, -, _, _, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | rs t _ _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nud t _ _ =>
    obtain ⟨hle, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | resolve t _ =>
    obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | send6 t f hop _ _ =>
    obtain ⟨hle, -, -, -, -, -, _, -, hrest⟩ := hs
    change q.arp.clock ≤ t ∧ q'.arp.clock = t
    by_cases hmc : _root_.Link.Nd.isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      refine ⟨hle, ?_⟩
      dsimp only [_root_.Link.Calls.State.at]
      split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest
      refine ⟨hle, ?_⟩
      dsimp only [_root_.Link.Calls.State.at]
      split <;> rfl
  | collect t _ =>
    obtain ⟨hle, _, _, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | collectDest _ => subst hs; rfl
  | collectRouter t _ =>
    obtain ⟨hle, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | routerExpires t _ =>
    obtain ⟨hle, _, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | age t _ _ =>
    obtain ⟨hle, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | address4 rq =>
    cases rq with
    | install a =>
      subst hs; change (if _ then _ else _ : _root_.Link.Calls.State).arp.clock = q.arp.clock
      split <;> rfl
    | withdraw _ => subst hs; rfl
  | request t _ _ _ =>
    obtain ⟨hle, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | confirm t _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨hle, rfl⟩
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hs; rfl
  | deviceRefusedSend _ _ _ | deviceRefusedOwn _ =>
    subst hs; rfl
  | up _ =>
    obtain ⟨_, _, -, rfl⟩ := hs; rfl

/-- Along any run from `State.initial c`, `q.arp.clock` equals `(rfc c).latest l`. -/
theorem runs_clock_eq_latest {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) :
    q.arp.clock = (_root_.Link.Calls.rfc c).latest l := by
  induction hrun with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    rw [Machines.Calls.latest_append]
    have hc := step_clock hstep
    cases ht : (_root_.Link.Calls.rfc c).time _ with
    | none =>
      rw [ht] at hc
      simp only [Machines.Rfc.latest, ht, Option.getD_none, Nat.max_zero]
      omega
    | some t =>
      rw [ht] at hc
      simp only [Machines.Rfc.latest, ht, Option.getD_some, Nat.max_zero]
      omega

/-- Under `Runs` and `StateInv`, `(rfc c).clock l now = max s.now.val now.val`. -/
theorem clock_eq_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : StateInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val now.val := by
  simp only [Machines.Rfc.clock, ← runs_clock_eq_latest hrun, inv.clock_eq]
  omega

/-- Single-step `At` from a per-event time predicate. -/
theorem at_of_time_eq {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev}
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some t) :
    (_root_.Link.Calls.rfc c).At t es := by
  intro e he t' ht'
  rcases ht e he with h | h
  · rw [h] at ht'; cases ht'
  · rw [h] at ht'; exact Option.some.inj ht'.symm

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

/-- `Kept` preservation across appending events `es` and crossed items `xs`. -/
theorem kept_extend {c : _root_.Link.Calls.Config}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc c).down)) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ es) (h ++ xs) := by
  refine
    { allowed := ⟨q', runs_append hrun hrun_es⟩
      below := by
        rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, hkept.below, hb]
      above := by
        rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, hkept.above, ha]
      up := by
        simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.up hu
      down := by
        simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.down hd }

/-- Every tentative own address has `dad.received = 0`. -/
def DadReceivedZero (s : ArrayLink) : Prop :=
  ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.received = 0#u32

/-- Extra state invariant tracked inside `TopRel` (existentially hidden inside `MeetsRfc`). -/
def TopExtra (s : ArrayLink) (q : _root_.Link.Calls.State) : Prop :=
  DadReceivedZero s ∧
  (s.nd.solicitations = 0#u8 → s.nd.solicit_at ≠ core.num.U64.MAX →
    ∀ a ∈ q.nd.ras, a < s.now.val)

/-- Clean non-overdue state at time `t` (no missed deadline, not overdue, no dropped NAs). -/
def CleanAt (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  q.nd.missedDeadline = false ∧
  ¬ q.nd.Overdue c t ∧
  ∃ live, q.nd.owedNa.Perm live ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live

/-- The concrete `Rel` predicate used to prove `MeetsRfc` for `ArrayLink`.
Includes `∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout` so that untimed
`header` `.Never .LocalNetwork` holds at every `now : U64` without emitting timed flushes. -/
def TopRel (c : _root_.Link.Calls.Config) (s : ArrayLink) (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q : _root_.Link.Calls.State,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h ∧
    StateInv c s q ∧
    TopExtra s q ∧
    (∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout)

theorem topExtra_tick {s : ArrayLink} {q : _root_.Link.Calls.State}
    (hex : TopExtra s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    TopExtra { s with now := now' } (q.at now'.val) :=
  ⟨hex.1, fun h0 hne a ha => Nat.lt_of_lt_of_le (hex.2 h0 hne a ha) hle⟩

theorem topExtra_with_missedDeadline {s : ArrayLink} {q : _root_.Link.Calls.State}
    (hex : TopExtra s q) (m : Bool) :
    TopExtra s { q with nd := { q.nd with missedDeadline := m } } := hex

/-- Pure `NdState.Overdue` is invariant when `missedDeadline` changes. -/
theorem overdue_with_missedDeadline (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (m : Bool) (t : Nat) :
    ({ n with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t :=
  Iff.rfl

/-- `CleanAt` is preserved by advancing the clock from `s.now` to `now'` when `t = now'.val`. -/
theorem cleanAt_tick {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now' : U64}
    (inv : StateInv c s q) (hle : s.now.val ≤ now'.val)
    (hclean : CleanAt c s q now'.val) :
    CleanAt c { s with now := now' } (q.at now'.val) now'.val := by
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm, hnod, live, hperm, hlive.imp fun {out sol} h => ?_⟩
  refine ⟨Nat.le_trans h.1 ?_, h.2⟩
  change q.arp.clock ≤ now'.val
  rw [inv.clock_eq]; exact hle

/-- `CleanAt` is preserved by any state update that leaves `s.nd`? No, `q.nd` (except `missedDeadline`),
`s.owed`, `s.owed_start`, `s.owed_len`, `s.address` unchanged and sets `q'.arp.clock ≥ q.arp.clock`. -/
theorem cleanAt_of_nd_eq {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    (hclean : CleanAt c s q t)
    (hclk : q.arp.clock ≤ q'.arp.clock)
    (hnd : { q'.nd with missedDeadline := false } = q.nd)
    (hnm' : q'.nd.missedDeadline = false)
    (haddr : s'.address = s.address)
    (howed : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    CleanAt c s' q' t := by
  have hnd_eq : q'.nd = q.nd := by
    cases hq : q'.nd
    rw [hq] at hnm' hnd
    simp only at hnm'
    subst hnm'
    exact hnd
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm', by rwa [hnd_eq], live, by rwa [hnd_eq], ?_⟩
  rw [howed, haddr]
  refine hlive.imp fun {out sol} h => ?_
  simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hnd_eq] using
    (And.intro (Nat.le_trans h.1 hclk) h.2 : sol.received ≤ q'.arp.clock ∧ _)

theorem runs_single {S E : Type} {step : S → E → S → Prop} {q q' : S} {e : E}
    (h : step q e q') : Machines.Rfc.Runs (fun x => x = q) step [e] q' :=
  .snoc (init := fun x => x = q) (.nil rfl) h

theorem nd_with_missed_false {n : _root_.Link.Calls.NdState} (h : n.missedDeadline = false) :
    { n with missedDeadline := false } = n := by
  cases n; simp only at h; subst h; rfl

/-- `StateInv.flush_expired` preserves `CleanAt` and `TopExtra`. -/
theorem flush_expired_clean {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = some q.arp.clock) ∧
      q'.arp.clock = q.arp.clock ∧
      StateInv c s q' ∧
      (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) ∧
      (TopExtra s q → TopExtra s q') ∧
      (∀ t, q.arp.clock ≤ t → CleanAt c s q t → CleanAt c s q' t) := by
  have haux : ∀ (n : Nat) (q0 : _root_.Link.Calls.State), StateInv c s q0 → q0.arp.table.length ≤ n →
      ∃ es q', Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es,
          (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
          (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
          (_root_.Link.Calls.rfc c).time e = some q0.arp.clock) ∧
        q'.arp.clock = q0.arp.clock ∧
        StateInv c s q' ∧
        (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) ∧
        q'.nd.ras = q0.nd.ras ∧
        (q0.nd.missedDeadline = false → ¬ q0.nd.Overdue c q0.arp.clock → q'.nd = q0.nd) := by
    intro n
    induction n with
    | zero =>
      intro q0 inv0 hlen
      have hemp : q0.arp.table = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact ⟨[], q0, .nil rfl, by simp, rfl, inv0, by simp [hemp], rfl, fun _ _ => rfl⟩
    | succ k ih =>
      intro q0 inv0 hlen
      by_cases hall : ∀ ea ∈ q0.arp.table, q0.arp.clock < ea.2 + c.station.timeout
      · exact ⟨[], q0, .nil rfl, by simp, rfl, inv0, hall, rfl, fun _ _ => rfl⟩
      · have hex : ∃ ea ∈ q0.arp.table, ea.2 + c.station.timeout ≤ q0.arp.clock := by
          by_contra hno; apply hall; intro ea hea; by_contra hle; exact hno ⟨ea, hea, by omega⟩
        obtain ⟨⟨e, a⟩, hmem, hexp⟩ := hex
        obtain ⟨m, hstep, inv1⟩ := inv0.flush_one e a hmem hexp
        have hlen1 : (q0.arp.table.erase (e, a)).length ≤ k := by
          have := List.length_erase_of_mem hmem; omega
        let q1 : _root_.Link.Calls.State :=
          { q0 with arp := { q0.arp with table := q0.arp.table.erase (e, a) },
                    nd := { q0.nd with missedDeadline := m } }
        obtain ⟨es, q', hruns, hsil, hclk, inv', hfresh, hras, hnd_eq⟩ := ih q1 inv1 hlen1
        refine ⟨.station (.flush q0.arp.clock e a) :: es, q', ?_, ?_, hclk, inv', hfresh, hras, ?_⟩
        · exact runs_append (runs_single hstep) hruns
        · intro ev hev
          rcases List.mem_cons.mp hev with rfl | hrest
          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · exact hsil ev hrest
        · intro hnm hnod
          obtain ⟨_, m', -, hm', hq1_eq, -⟩ := hstep
          have hm_eq : m' = m := by
            have := congrArg (fun st => st.nd.missedDeadline) hq1_eq
            exact this.symm
          have hm_false : m = false := by
            cases hm : m with
            | false => rfl
            | true =>
              exfalso
              rw [← hm_eq] at hm
              rcases hm'.mp hm with h1 | h2
              · rw [hnm] at h1; cases h1
              · exact hnod h2
          have hq1_nd : q1.nd = q0.nd := by
            change { q0.nd with missedDeadline := m } = q0.nd
            rw [hm_false, ← hnm]
          have := hnd_eq (by rw [hq1_nd]; exact hnm) (by rw [hq1_nd]; exact hnod)
          rw [hq1_nd] at this
          exact this
  obtain ⟨es, q', hruns, hsil, hclk, inv', hfresh, hras, hnd_eq⟩ :=
    haux q.arp.table.length q inv (le_refl _)
  refine ⟨es, q', hruns, hsil, hclk, inv', hfresh, fun hex => ⟨hex.1, fun h0 hne a ha => ?_⟩,
    fun t hle hclean => ?_⟩
  · rw [hras] at ha; exact hex.2 h0 hne a ha
  · have hnod0 : ¬ q.nd.Overdue c q.arp.clock := by
      intro hod
      apply hclean.2.1
      refine ⟨hod.1, ?_⟩
      rcases hod.2 with ⟨a, d, h1, h2⟩ | ⟨a, en, h1, h2⟩ | ⟨a, act, h1, h2⟩ | ⟨sol, h1, h2, h3, h4⟩
      · left; refine ⟨a, d, h1, ?_⟩
        rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
        · exact Or.inl ⟨x, Nat.lt_of_lt_of_le y hle⟩
        · exact Or.inr ⟨x, Nat.lt_of_lt_of_le y hle⟩
      · right; left; refine ⟨a, en, h1, ?_⟩
        rcases h2 with ⟨x, y⟩ | ⟨x, y1, y2, y3⟩
        · exact Or.inl ⟨x, Nat.lt_of_lt_of_le y hle⟩
        · exact Or.inr ⟨x, y1, y2, Nat.lt_of_lt_of_le y3 hle⟩
      · right; right; left; exact ⟨a, act, h1, Nat.lt_of_lt_of_le h2 hle⟩
      · right; right; right; exact ⟨sol, h1, h2, h3, Nat.lt_of_lt_of_le h4 hle⟩
    have hnd := hnd_eq hclean.1 hnod0
    exact cleanAt_of_nd_eq hclean (le_of_eq hclk.symm)
      (by rw [hnd]; exact nd_with_missed_false hclean.1)
      (by rw [hnd]; exact hclean.1) rfl rfl

/-- `Link.write_request` preserves `StateInv`, `TopExtra`, and `CleanAt` (using `flush_expired_clean`
followed by a single `.station (.request ...)` step). -/
theorem write_request_preserves_nd {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx)
    (hidx_lt : idx.val < 8) (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ s' out' es q',
      fictionet_layer_link.Link.write_request Mem s out = ok (s', out') ∧
      out'.val.length = 60 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (TopExtra s q → TopExtra s' q') ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) := by
  obtain ⟨idx', hidx', -, hok, -⟩ := wanted_spec s s.now
  rw [hwanted, ok.injEq] at hidx'; subst hidx'
  obtain ⟨hpos, hunh, n, hn_get, hku, hwy, hspaced⟩ := hok hidx_lt
  unfold fictionet_layer_link.Link.write_request
  rw [hwanted, Std.bind_ok, neighbours_len_eq, Std.bind_ok]
  have hne8 : idx ≠ 8#usize := fun e => by rw [e] at hidx_lt; simp at hidx_lt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne8)]
  simp only [mem_nb_ref, mem_nb_mut, mem_addrs_ref, array_as_ref_eq, array_as_mut_eq, Std.bind_ok]
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice idx
      (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn0_eq : n0 = n := by
    simp only [Array.val_to_slice] at hn0v
    rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
    exact hn0v.trans (Option.some.inj hn_get)
  subst n
  obtain ⟨⟨n1, back_nb⟩, hidx_mut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.neighbours.to_slice idx
      (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
  have hn1_eq : n1 = n0 := by
    simp only [Array.val_to_slice] at hn1v hn0v
    exact hn1v.trans hn0v.symm
  rw [hn1_eq] at hidx_mut
  obtain ⟨sender, hsender, hsenderv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.addresses.to_slice 0#usize
      (by simp [Slice.length, Array.val_to_slice, addrs_len_4]))
  let n_new : Neighbour := { n0 with want := .No, asked := .At s.now }
  let s1_nb := arrayMutBack s.neighbours (back_nb n_new)
  let s1 : ArrayLink := { s with neighbours := s1_nb }
  let arpOut : ArpOut := { operation := 1#u16, target_link := Std.Array.repeat 6#usize 0#u8, target := n0.address, sender := sender }
  obtain ⟨out', hwa, hout'_len, hwa_bytes⟩ := write_arp_spec s1 arpOut out hout_len
  obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
  let s' : ArrayLink := { s1 with arp_due := due1 }
  have hrun : (do
    let n' ← s.neighbours.to_slice.index_usize idx
    let (s1', as_mut_back) := (s.neighbours.to_slice, arrayMutBack s.neighbours)
    let (n1', index_mut_back) ← s1'.index_mut_usize idx
    let a := Std.Array.repeat 6#usize 0#u8
    let i1 ← s.addresses.to_slice.index_usize 0#usize
    let t := as_mut_back (index_mut_back { n1' with want := .No, asked := .At s.now })
    let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
      { operation := 1#u16, target_link := a, target := n'.address, sender := i1 } out
    let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
    ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out') := by
    rw [hn0, Std.bind_ok]
    change (do
      let (n1', index_mut_back) ← s.neighbours.to_slice.index_mut_usize idx
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (index_mut_back { n1' with want := .No, asked := .At s.now })
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hidx_mut, Std.bind_ok]
    change (do
      let a := Std.Array.repeat 6#usize 0#u8
      let i1 ← s.addresses.to_slice.index_usize 0#usize
      let t := arrayMutBack s.neighbours (back_nb n_new)
      let out1 ← fictionet_layer_link.Link.write_arp Mem { s with neighbours := t }
        { operation := 1#u16, target_link := a, target := n0.address, sender := i1 } out
      let i2 ← fictionet_layer_link.Link.next_arp Mem { s with neighbours := t }
      ok ({ s with neighbours := t, arp_due := i2 }, out1)) = ok (s', out')
    rw [hsender, Std.bind_ok]
    change (do
      let out1 ← fictionet_layer_link.Link.write_arp Mem s1 arpOut out
      let i2 ← fictionet_layer_link.Link.next_arp Mem s1
      ok ({ s1 with arp_due := i2 }, out1)) = ok (s', out')
    rw [hwa, Std.bind_ok, hdue1, Std.bind_ok]
  obtain ⟨es1, q1, hruns1, hsil1, hclk1, inv1, hfresh1, hex1, hclean1⟩ := flush_expired_clean inv
  have hq1_clk : q1.arp.clock = s.now.val := by rw [hclk1, inv.clock_eq]
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, 1, s.address.val.map _root_.Link.ofWire,
      bytes4 sender, (Std.Array.repeat 6#usize 0#u8).val.map _root_.Link.ofWire, bytes4 n0.address⟩
  let r : _root_.Link.Eth.Request :=
    ⟨macOf BROADCAST, macOf s.address, none, .typed _root_.Link.Eth.etherTypeArp (_root_.Link.Arp.bytes pkt)⟩
  have hbc : macOf BROADCAST = _root_.Link.Eth.broadcast := by decide +kernel
  have hsender_mem : sender ∈ s.addresses.val.take s.addresses_len.val := by
    have hget0 : (s.addresses.val.take s.addresses_len.val)[0]? = some sender := by
      rw [List.getElem?_take_of_lt hpos, List.getElem?_eq_getElem (by rw [addrs_len_4]; decide)]
      simp only [Array.val_to_slice] at hsenderv
      rw [hsenderv]; rfl
    exact List.mem_of_getElem? hget0
  have hsender_q1 : (0x0800, bytes4 sender) ∈ q1.addrs4 := (ours_iff_mem_addrs4 inv1 sender).mpr hsender_mem
  have hn0_mem : n0 ∈ s.neighbours.val := List.mem_of_getElem? hn_get
  have huni := inv1.nb_want_unicast n0 hn0_mem hku hwy
  have hnot_in_tbl : ¬ ∃ e ∈ q1.arp.tbl, e.pro = _root_.Link.Eth.etherTypeIPv4 ∧ e.spa = bytes4 n0.address := by
    rintro ⟨e, he, hpro, hspa⟩
    obtain ⟨ea, hea_mem, rfl⟩ := List.mem_map.mp he
    have hlt_ea : s.now.val < ea.2 + s.keep_ms.val := by
      have := hfresh1 ea hea_mem; rw [hq1_clk, inv1.station_timeout] at this; exact this
    rcases inv1.table_in_nb ea hea_mem hlt_ea with ⟨m, hm_mem, hmk, hmea, -, -⟩ | ⟨u, hu, hle_u⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      have haddr_eq : s.neighbours.val[j].address = n0.address := by
        apply bytes4_inj; rw [← hspa, hmea]
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj, hku] at hmk; cases hmk
      · exact inv1.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
          (by rw [hmk]; intro hc; cases hc) (by rw [hku]; intro hc; cases hc) haddr_eq
    · rw [hu] at hunh; omega
  have hwf_pkt : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], by simp [pkt]⟩
    · simp [pkt, s.address.property, (Std.Array.repeat 6#usize 0#u8).property]
    · simp [pkt, bytes4_length]
    · simp [pkt, s.address.property]
    · simp [pkt, bytes4_length]
  have heth_req : _root_.Link.Arp.EthRequestEncodes (q1.station c).st q1.arp.tbl
      _root_.Link.Eth.etherTypeIPv4 (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire) := by
    have hst_hw : (q1.station c).st.hw = s.address.val.map _root_.Link.ofWire := inv1.station_hw
    refine ⟨inv1.station_hrd, ⟨hnot_in_tbl, ?_, hwf_pkt⟩, ?_, ?_⟩
    · refine ⟨bytes4 sender, ?_, by simp [bytes4_length], inv1.station_hrd.symm, rfl, rfl,
        hst_hw.symm, rfl, ?_, rfl⟩
      · simpa [_root_.Link.Calls.State.station, _root_.Link.Eth.etherTypeIPv4] using hsender_q1
      · simp [pkt, hst_hw, s.address.property, (Std.Array.repeat 6#usize 0#u8).property]
    · refine ⟨by rw [macOf_toList, hst_hw], rfl, hbc⟩
    · have hsrc_ind : _root_.Link.Eth.isGroup (macOf s.address) = false := by
        rw [← inv1.station_mac]; exact c.station.recog.station_individual
      have hlen28 : (_root_.Link.Arp.bytes pkt).length = 28 := by
        simp [_root_.Link.Arp.bytes, pkt, s.address.property, (Std.Array.repeat 6#usize 0#u8).property, bytes4_length, _root_.Link.u16]
      have hbytes' : out'.val.map _root_.Link.ofWire =
          _root_.Link.Eth.header r ++ _root_.Link.Arp.bytes pkt ++ List.replicate 18 0 := by
        simpa [r, pkt, arpOut, s1] using hwa_bytes
      rw [hbytes']
      exact eth_encodes_arp_frame (macOf BROADCAST) (macOf s.address) hsrc_ind pkt hwf_pkt hlen28
  have hsp_app : _root_.Link.Arp.RequestSpacing
      (((q1.arp.asked.filter (·.1 = bytes4 n0.address)).map (·.2)) ++ [s.now.val]) := by
    apply request_spacing_append _ _ (inv1.asked_spacing (bytes4 n0.address))
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp_mem, hp_eq⟩ := List.mem_filter.mp hp
    have hp1 : p.1 = bytes4 n0.address := of_decide_eq_true hp_eq
    rcases inv1.asked_bound p hp_mem with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      have haddr_eq : s.neighbours.val[j].address = n0.address := bytes4_inj (hm_addr.trans hp1)
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hma
        rw [hma] at hspaced; omega
      · exfalso
        exact inv1.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
          hmk (by rw [hku]; intro hc; cases hc) haddr_eq
    · exact h1000
  let ev_req : _root_.Link.Calls.Ev :=
    .station (.request s.now.val (bytes4 n0.address) pkt r (out'.val.map _root_.Link.ofWire))
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q1 with
      arp := { q1.arp with asked := q1.arp.asked ++ [(bytes4 n0.address, s.now.val)], clock := s.now.val }
      nd := { q1.nd with missedDeadline := m } }
  have hstep_req : _root_.Link.Calls.Step c q1 ev_req q' := by
    refine ⟨q'.arp, m, ⟨by rw [hq1_clk], bytes4_ne_broadcast huni.1, bytes4_not_multicast huni.2,
      heth_req, hsp_app, rfl⟩, hm, rfl, fun _ _ _ h => by cases h⟩
  have hs1_nb_val : s'.neighbours.val = s.neighbours.val.set idx.val n_new := by
    change (arrayMutBack s.neighbours (back_nb n_new)).val = _
    have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
      rw [hback_nb, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
  have hinv' : StateInv c s' q' :=
    { inv1 with
      clock_eq := rfl
      owed_nd_rel := by
        obtain ⟨d, lv, h1, h2, h3⟩ := inv1.owed_nd_rel
        refine ⟨d, lv, h1, fun x hx => ?_,
          h3.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q', hq1_clk] using h⟩
        rcases h2 x hx with hmd | hrest
        · exact Or.inl (hm.mpr (Or.inl hmd))
        · exact Or.inr hrest
      nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
        rw [hs1_nb_val] at hm1 hm2
        have hget1 : ∀ k (hk : k < 8) (m : Neighbour), (s.neighbours.val.set idx.val n_new)[k]? = some m →
            ∃ m0, s.neighbours.val[k]? = some m0 ∧ m.kept = m0.kept ∧ m.address = m0.address := by
          intro k hk m hm
          by_cases hki : k = idx.val
          · subst hki
            rw [List.getElem?_set_self (by rw [hnb8]; exact hk)] at hm
            cases hm; exact ⟨n0, hn_get, rfl, rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hm
            exact ⟨m, hm, rfl, rfl⟩
        obtain ⟨m1', hm1', hk1, ha1⟩ := hget1 i hi m1 hm1
        obtain ⟨m2', hm2', hk2, ha2⟩ := hget1 j hj m2 hm2
        rw [ha1, ha2]
        exact inv1.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 ▸ hne1) (hk2 ▸ hne2)
      nb_resolved_in_table := fun m hm hmr hmu => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji; rw [List.getElem_set_self] at hmr; simp [n_new, hku] at hmr
        · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
          have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
          exact inv1.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
      table_in_nb := fun ea hea hlt => by
        rcases inv1.table_in_nb ea hea hlt with ⟨m, hm_mem, hmk, hmea, hle_m, hmu⟩ | hun
        · left
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
          have hji : j ≠ idx.val := by
            intro heq; subst heq
            have hmj : s.neighbours.val[idx.val] = n0 := by
              rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
            rw [hmj, hku] at hmk; cases hmk
          refine ⟨s.neighbours.val[j], ?_, hmk, hmea, hle_m, hmu⟩
          rw [hs1_nb_val]
          have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈
              s.neighbours.val.set idx.val n_new := List.getElem_mem _
          rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
        · exact Or.inr hun
      asked_bound := fun p hp => by
        rcases List.mem_append.mp hp with hp_old | hp_new
        · rcases inv1.asked_bound p hp_old with ⟨m, hm_mem, hmk, hm_addr, a, hma, hpa⟩ | h1000
          · left
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
            by_cases hji : j = idx.val
            · subst hji
              have hmj : s.neighbours.val[idx.val] = n0 := by
                rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
              have hale := inv1.nb_asked_le _ hm_mem a hma
              refine ⟨n_new, ?_, by simp [n_new, hku], by dsimp [n_new]; rw [← hmj]; exact hm_addr, s.now, rfl, by omega⟩
              rw [hs1_nb_val]
              have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hj) ∈
                  s.neighbours.val.set idx.val n_new := List.getElem_mem _
              rwa [List.getElem_set_self] at hmem'
            · refine ⟨s.neighbours.val[j], ?_, hmk, hm_addr, a, hma, hpa⟩
              rw [hs1_nb_val]
              have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈
                  s.neighbours.val.set idx.val n_new := List.getElem_mem _
              rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
          · exact Or.inr h1000
        · simp only [List.mem_singleton] at hp_new; subst hp_new
          left
          refine ⟨n_new, ?_, by simp [n_new, hku], rfl, s.now, rfl, le_refl _⟩
          rw [hs1_nb_val]
          have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set, hnb8]; exact hidx_lt) ∈
              s.neighbours.val.set idx.val n_new := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'
      asked_spacing := fun target => by
        dsimp only [q']
        rw [List.filter_append, List.map_append]
        by_cases ht : target = bytes4 n0.address
        · subst ht; simpa using hsp_app
        · have hne : ¬ (bytes4 n0.address = target) := fun e => ht e.symm
          simpa [hne] using inv1.asked_spacing target
      nb_asked_le := fun m hm a hma => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji; rw [List.getElem_set_self] at hma; cases hma; exact le_refl _
        · rw [List.getElem_set_ne (Ne.symm hji)] at hma
          exact inv1.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
      arp_due_bound := fun hp => (hdue1_pos hp).1
      nb_want_unicast := fun m hm hmk hmw => by
        rw [hs1_nb_val] at hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        by_cases hji : j = idx.val
        · subst hji; rw [List.getElem_set_self] at hmw; simp [n_new] at hmw
        · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
          exact inv1.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw }
  refine ⟨s', out', es1 ++ [ev_req], q', hrun, hout'_len, .snoc hruns1 hstep_req, ?_, ?_, ?_, ?_, ?_, hinv', ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.2.1)]; rfl
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rw [(hsil1 e h1).2.2.2.2, inv.clock_eq]
    · simp only [List.mem_singleton] at h2; subst h2; rfl
  · intro hex; exact hex1 hex
  · intro hcl
    have hcl1 := hclean1 s.now.val (by rw [inv.clock_eq]) hcl
    have hm_f : m = false := by
      cases hm_eq : m with
      | false => rfl
      | true =>
        exfalso; rcases hm.mp hm_eq with h1 | h2
        · rw [hcl1.1] at h1; cases h1
        · exact hcl1.2.1 h2
    exact cleanAt_of_nd_eq hcl1 (by rw [hq1_clk])
      (by dsimp only [q']; exact nd_with_missed_false hcl1.1)
      hm_f rfl rfl

/-! ### Trivial `Takes` / `Layer` / `Holds` trait method specs (self-contained) -/

theorem refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (why : fictionet_interface_packets.Taken) :
    linkTakes.refused s now why = ok s ∧
    _root_.Link.Calls.Step c q (.station .taken) q ∧
    (_root_.Link.Calls.rfc c).below (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).above (.station .taken) = [.taken] ∧
    (_root_.Link.Calls.rfc c).up (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).down (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).time (.station .taken) = none ∧
    StateInv c s q := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, inv⟩
  exact ⟨q.arp, q.nd.missedDeadline, rfl, rfl, by cases q; rfl, fun _ _ _ h => by cases h⟩

theorem unsent_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (f : fictionet_interface_datagrams.SendRefusal) :
    linkLayer.unsent s now f = ok s ∧
    _root_.Link.Calls.Step c q (.deviceRefusedOwn (readSendRefusal f)) q ∧
    (_root_.Link.Calls.rfc c).below (.deviceRefusedOwn (readSendRefusal f)) =
      [.deviceRefused (readSendRefusal f)] ∧
    (_root_.Link.Calls.rfc c).above (.deviceRefusedOwn (readSendRefusal f)) = [] ∧
    (_root_.Link.Calls.rfc c).up (.deviceRefusedOwn (readSendRefusal f)) = [] ∧
    (_root_.Link.Calls.rfc c).down (.deviceRefusedOwn (readSendRefusal f)) = [.deviceRequest] ∧
    (_root_.Link.Calls.rfc c).time (.deviceRefusedOwn (readSendRefusal f)) = none ∧
    StateInv c s q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

theorem header_now_device_refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (f : fictionet_interface_datagrams.SendRefusal) :
    _root_.Link.Calls.Step c q
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) q ∧
    (_root_.Link.Calls.rfc c).below
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.deviceRefused (readSendRefusal f)] ∧
    (_root_.Link.Calls.rfc c).above
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.sendRequest (readAddress rq.next_hop) rq.bytes.val] ∧
    (_root_.Link.Calls.rfc c).up
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.sendRefused (readSendRefusal f)] ∧
    (_root_.Link.Calls.rfc c).down
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.deviceRequest] ∧
    (_root_.Link.Calls.rfc c).time
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) = none ∧
    StateInv c s q :=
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
    s'.arp_due.val < U64.max := by
  unfold fictionet_layer_link.Link.request_header at hreq
  by_cases hlt : s.now < s.arp_due
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hreq
    rw [ok.injEq, Prod.mk.injEq] at hreq
    obtain ⟨-, rfl⟩ := hreq
    exact harp_lt
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hreq
    obtain ⟨idx, hidx, -, -, -⟩ := wanted_spec s s.now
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
          ok.injEq, Prod.mk.injEq] at hreq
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

theorem first_free_loop_congr (s₁ s₂ : ArrayLink) (hnb : s₁.neighbours = s₂.neighbours) (now : U64) :
    ∀ (k : Nat) (at' : Usize), at'.val ≤ 8 → 8 - at'.val = k →
      fictionet_layer_link.Link.first_free_loop Mem s₁ now 8#usize at' =
        fictionet_layer_link.Link.first_free_loop Mem s₂ now 8#usize at'
  | 0, at', hle, hk => by
    have h8 : (8#usize).val = 8 := rfl
    have heq : at' = 8#usize := UScalar.eq_of_val_eq (by omega)
    rw [heq, fictionet_layer_link.Link.first_free_loop.eq_1, fictionet_layer_link.Link.first_free_loop.eq_1]
    simp
  | k + 1, at', hle, hk => by
    have h8 : (8#usize).val = 8 := rfl
    have h1 : (1#usize).val = 1 := rfl
    have hlt : at' < 8#usize := by change at'.val < (8#usize).val; omega
    rw [fictionet_layer_link.Link.first_free_loop.eq_1, fictionet_layer_link.Link.first_free_loop.eq_1]
    have hfa : fictionet_layer_link.Link.free Mem s₁ at' now =
        fictionet_layer_link.Link.free Mem s₂ at' now := by
      unfold fictionet_layer_link.Link.free fictionet_layer_link.Link.held
      rw [hnb]
    obtain ⟨b, hb, -⟩ := free_spec s₂ at' now (by omega)
    simp only [hlt, ↓reduceIte, hfa, hb, Std.bind_ok]
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      simp only [hat1, Std.bind_ok]
      exact first_free_loop_congr s₁ s₂ hnb now k at1 (by omega) (by omega)

theorem free_place_congr (s₁ s₂ : ArrayLink)
    (hnb : s₁.neighbours = s₂.neighbours) (hnow : s₁.now = s₂.now) :
    fictionet_layer_link.Link.free_place Mem s₁ s₁.now =
      fictionet_layer_link.Link.free_place Mem s₂ s₂.now := by
  unfold fictionet_layer_link.Link.free_place fictionet_layer_link.Link.first_empty
    fictionet_layer_link.Link.first_free
  rw [neighbours_len_eq, neighbours_len_eq, hnb, hnow]
  simp only [Std.bind_ok]
  congr 1; funext empty
  split
  · rfl
  · exact first_free_loop_congr s₁ s₂ hnb s₂.now 8 0#usize (by decide) (by decide)

/-- Strengthening of `resolve4_spec` for the full-table (`free_place = 8`) case:
when `resolve4` finds no free place and no `Unresolved ∧ Yes` slot, it sets `arp_due` to
`min (next_arp) (activeAt (freed_at))`, which is strictly `> s'.now` whenever `s'.now < U64.max - 1`. -/
theorem resolve4_busy_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U32)
    (hcond : s.addresses_len.val > 0 ∨ ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val)
    (hne_max : addr ≠ core.num.U32.MAX) (hne_14 : addr.val / 2 ^ 28 ≠ 14)
    (hnot : ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    {s' : ArrayLink}
    (hres : fictionet_layer_link.Link.resolve4 Mem s s.now addr = ok s') :
    s'.arp_due.val < U64.max ∧
    ((s'.addresses_len.val = 0 ∧ ∃ u : U64, s'.unheld_since = .At u ∧ s'.now.val < u.val + s'.keep_ms.val) ∨
     (s'.addresses_len.val > 0 ∧
       ((∃ n ∈ s'.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
        (fictionet_layer_link.Link.free_place Mem s' s'.now = ok 8#usize ∧
          (s'.now.val < U64.max - 1 → s'.now.val < s'.arp_due.val))))) := by
  obtain ⟨s1, hres1, hs1_f, -, hpost⟩ := resolve4_spec inv addr
  rw [hres1, ok.injEq] at hres; subst hres
  obtain ⟨hlt_max, hcases⟩ := hpost hcond hne_max hne_14 hnot
  refine ⟨hlt_max, ?_⟩
  rcases hcases with h0 | ⟨hpos, hunres | hall_busy⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hpos, Or.inl hunres⟩
  · right; refine ⟨hpos, ?_⟩
    by_cases hex : ∃ n ∈ s1.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes
    · exact Or.inl hex
    · right
      -- Trace `resolve4` to show it took the `free_place = 8` branch!
      unfold fictionet_layer_link.Link.resolve4 at hres1
      have hsh_sp : (addr >>> 28#i32) ⦃ sh => sh.val = addr.val / 2 ^ 28 ⦄ := by
        step as ⟨sh, hshv⟩; rw [hshv, Nat.shiftRight_eq_div_pow]
      obtain ⟨sh, hsh, hsh_val⟩ := LinkStationSend.ok_of_spec hsh_sp
      rw [hsh, Std.bind_ok] at hres1
      have hnskip : ¬ (((addr = core.num.U32.MAX) || (sh = 14#u32)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
        exact ⟨hne_max, fun e => hne_14 (by rw [← hsh_val, e]; rfl)⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnskip)] at hres1
      have hs1_addr0 : s1.addresses_len = s.addresses_len := by rw [hs1_f]
      have hne0 : s.addresses_len ≠ 0#usize := fun e => by rw [hs1_addr0, e] at hpos; simp at hpos
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), neighbours_len_eq, Std.bind_ok] at hres1
      obtain ⟨idx, hidx, hidx_le, hidx_ok, -⟩ := place_of_spec s addr
      rw [hidx, Std.bind_ok] at hres1
      have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
      by_cases hlt8 : idx < 8#usize
      · exfalso
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt8)] at hres1
        have hidx_lt : idx.val < 8 := hlt8
        obtain ⟨n, hn_get, -, haddr⟩ := hidx_ok hidx_lt
        rw [held_eq_spec, Std.bind_ok, hn_get] at hres1
        have hnh : ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val) :=
          hnot n (List.mem_of_getElem? hn_get) haddr
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hnh])), mem_nb_mut, array_as_mut_eq, Std.bind_ok] at hres1
        obtain ⟨⟨n1, back_nb⟩, hmut, -, hback_nb⟩ := LinkStationSend.ok_of_spec
          (Slice.index_mut_usize_spec s.neighbours.to_slice idx
            (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
        change (do let (n', index_mut_back) ← s.neighbours.to_slice.index_mut_usize idx; let st' : ArrayLink := { s with neighbours := arrayMutBack s.neighbours (index_mut_back { n' with kept := .Unresolved, want := .Yes }) }; let ready ← fictionet_layer_link.Link.ready_at Mem st' idx; fictionet_layer_link.Link.ask_at Mem st' ready) = ok s1 at hres1
        rw [hmut, Std.bind_ok] at hres1
        let n_new : Neighbour := { n1 with kept := .Unresolved, want := .Yes }
        let st : ArrayLink := { s with neighbours := arrayMutBack s.neighbours (back_nb n_new) }
        obtain ⟨rdy, hrdy, -⟩ := ready_at_spec st idx hidx_lt
        obtain ⟨sa, hask, hsa_f, -, -⟩ := ask_at_spec st rdy
        change (do let r ← fictionet_layer_link.Link.ready_at Mem st idx; fictionet_layer_link.Link.ask_at Mem st r) = ok s1 at hres1
        rw [hrdy, Std.bind_ok, hask, ok.injEq] at hres1
        subst hres1
        apply hex
        refine ⟨n_new, ?_, rfl, rfl⟩
        rw [hsa_f]
        have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
          rw [hback_nb, slice_set_val, Array.val_to_slice]
        change n_new ∈ (arrayMutBack s.neighbours (back_nb n_new)).val
        rw [arrayMutBack_val _ _ (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
        have hmem := List.getElem_mem (l := s.neighbours.val.set idx.val n_new)
          (n := idx.val) (by rw [List.length_set, hnb8]; exact hidx_lt)
        rwa [List.getElem_set_self] at hmem
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt8)] at hres1
        obtain ⟨fp, hfp, hfp_le, -, hfp_full⟩ := free_place_spec s s.now
        rw [hfp, Std.bind_ok] at hres1
        by_cases hfp8 : fp = 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfp8)] at hres1
          obtain ⟨fr, hfr, hfr_le, hfr_ex⟩ := freed_at_spec s
          obtain ⟨na, hna, -, hnapos⟩ := next_arp_spec s
          rw [hfr, Std.bind_ok, hna, Std.bind_ok] at hres1
          obtain ⟨sa, hask, hsa_f, hsa_due, -⟩ := ask_at_spec { s with arp_due := na } fr
          rw [hask, ok.injEq] at hres1
          subst hres1
          have hsa_eq : sa = { s with arp_due := sa.arp_due } := by
            rw [hsa_f]
          have hfp_sa : fictionet_layer_link.Link.free_place Mem sa sa.now = ok 8#usize := by
            rw [free_place_congr sa s (by rw [hsa_eq]) (by rw [hsa_eq]), hfp, hfp8]
          refine ⟨hfp_sa, fun hnow_lt => ?_⟩
          have hna_max : na.val = U64.max := by
            rcases (hnapos (by rw [← hs1_addr0]; exact hpos)).2 with hm | ⟨n, hn, hku, hwy, -⟩
            · exact hm
            · exfalso; apply hex; refine ⟨n, ?_, hku, hwy⟩; rw [hsa_eq]; exact hn
          have hfr_gt : s.now.val < fr.val := by
            obtain ⟨n, hn, hfr_eq⟩ := hfr_ex
            rw [hfr_eq]
            have hn_sa : n ∈ sa.neighbours.val := by rw [hsa_eq]; exact hn
            rcases hall_busy n hn_sa with ⟨hres_k, hlt_u⟩ | ⟨t, ht, hlt_t⟩
            · simp only [hres_k, ↓reduceIte]
              exact Nat.lt_of_lt_of_le hlt_u (le_max_right _ _)
            · rw [ht]; unfold whenReady; dsimp only
              have := u64_max_nat
              have hlt_min : s.now.val < min U64.max (t.val + 1000) := by
                have hsa_now : sa.now = s.now := by rw [hsa_eq]
                rw [hsa_now] at hnow_lt
                omega
              exact Nat.lt_of_lt_of_le hlt_min (le_max_left _ _)
          rw [hsa_due, hna_max]
          unfold activeAt
          have hsa_now : sa.now = s.now := by rw [hsa_eq]
          rw [hsa_now] at hnow_lt ⊢
          have := u64_max_nat; omega
        · exfalso
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfp8)] at hres1
          have hfp_lt : fp.val < 8 := by
            have : fp.val ≠ 8 := fun e => hfp8 (UScalar.eq_of_val_eq e)
            omega
          rw [mem_nb_mut, array_as_mut_eq, Std.bind_ok] at hres1
          obtain ⟨nb_s1, hupd, hupdv⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s.neighbours.to_slice fp { NO_NEIGHBOUR with address := addr }
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hfp_lt))
          change (do let s1' ← s.neighbours.to_slice.update fp { NO_NEIGHBOUR with address := addr }; let (s2', as_mut_back1) ← Array.Insts.CoreConvertAsMutSlice.as_mut (arrayMutBack s.neighbours s1'); let (n', index_mut_back) ← s2'.index_mut_usize fp; let st' : ArrayLink := { s with neighbours := as_mut_back1 (index_mut_back { n' with kept := .Unresolved, want := .Yes }) }; let ready ← fictionet_layer_link.Link.ready_at Mem st' fp; fictionet_layer_link.Link.ask_at Mem st' ready) = ok s1 at hres1
          rw [hupd, Std.bind_ok, array_as_mut_eq, Std.bind_ok] at hres1
          let st1 : ArrayLink := { s with neighbours := arrayMutBack s.neighbours nb_s1 }
          have hst1_nb : st1.neighbours.val = s.neighbours.val.set fp.val { NO_NEIGHBOUR with address := addr } := by
            change (arrayMutBack s.neighbours nb_s1).val = _
            have hnb_v : nb_s1.val = s.neighbours.val.set fp.val { NO_NEIGHBOUR with address := addr } := by
              rw [hupdv, slice_set_val, Array.val_to_slice]
            rw [arrayMutBack_val _ _ (by rw [hnb_v, List.length_set, hnb8]; rfl), hnb_v]
          obtain ⟨⟨n1, back_nb⟩, hmut, -, hback_nb⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec st1.neighbours.to_slice fp
              (by simp [Slice.length, Array.val_to_slice, hst1_nb, hnb8]; exact hfp_lt))
          change (do
            let (n1, back_nb) ← st1.neighbours.to_slice.index_mut_usize fp
            let t := arrayMutBack st1.neighbours (back_nb { n1 with kept := .Unresolved, want := .Yes })
            let ready ← fictionet_layer_link.Link.ready_at Mem { st1 with neighbours := t } fp
            fictionet_layer_link.Link.ask_at Mem { st1 with neighbours := t } ready) = ok s1 at hres1
          rw [hmut, Std.bind_ok] at hres1
          let n_new : Neighbour := { n1 with kept := .Unresolved, want := .Yes }
          let st2 : ArrayLink := { st1 with neighbours := arrayMutBack st1.neighbours (back_nb n_new) }
          obtain ⟨rdy, hrdy, -⟩ := ready_at_spec st2 fp hfp_lt
          obtain ⟨sa, hask, hsa_f, -, -⟩ := ask_at_spec st2 rdy
          change (do let r ← fictionet_layer_link.Link.ready_at Mem st2 fp; fictionet_layer_link.Link.ask_at Mem st2 r) = ok s1 at hres1
          rw [hrdy, Std.bind_ok, hask, ok.injEq] at hres1
          subst hres1
          apply hex
          refine ⟨n_new, ?_, rfl, rfl⟩
          rw [hsa_f]
          have hbn : (back_nb n_new).val = st1.neighbours.val.set fp.val n_new := by
            rw [hback_nb, slice_set_val, Array.val_to_slice]
          change n_new ∈ (arrayMutBack st1.neighbours (back_nb n_new)).val
          rw [arrayMutBack_val _ _ (by rw [hbn, List.length_set, hst1_nb, List.length_set, hnb8]; rfl), hbn]
          have hmem := List.getElem_mem (l := st1.neighbours.val.set fp.val n_new)
            (n := fp.val) (by rw [List.length_set, hst1_nb, List.length_set, hnb8]; exact hfp_lt)
          rwa [List.getElem_set_self] at hmem

/-! ## Section 3: Modular `TopDeps` bundle (exact sibling module theorem interfaces) -/

/-- All sibling-module theorems (`LinkLayerProgress`, `LinkLayerEthArrive`, `LinkLayerNdWire`,
`LinkLayerNdCore`, `LinkLayerNdRecv`) required to instantiate `MeetsRfc` on `ArrayLink`. -/
structure TopDeps (c : _root_.Link.Calls.Config) : Type where
  -- 1. From `LinkLayerProgress`
  rank : ArrayLink → Nat
  onTime_of_stateInv : ∀ {s s' : ArrayLink} {l es : List _root_.Link.Calls.Ev}
    {q q' : _root_.Link.Calls.State} {t t' : Nat},
    Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q →
    Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' →
    StateInv c s q → StateInv c s' q' →
    s.now.val ≤ t' → q'.arp.clock ≤ t →
    (CleanAt c s q t' → CleanAt c s' q' t) →
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t'
  ready_owed_offset_spec : ∀ (s : ArrayLink),
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
    ∃ off : Usize,
      discovery.Link.ready_owed_offset Mem s = ok off ∧
      off.val ≤ s.owed_len.val ∧
      (∀ j < off.val,
        ∃ out, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j]? = some (.Nd out) ∧
          out.target_link = .Resolve) ∧
      (off.val < s.owed_len.val →
        match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[off.val]? with
        | some (.Arp _) => True
        | some (.Nd out) => out.target_link = .Known
        | none => False)
  wake_eval : ∀ (s : ArrayLink),
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
    ∃ off w,
      discovery.Link.ready_owed_offset Mem s = ok off ∧
      linkLayer.wake s = ok w ∧
      off.val ≤ s.owed_len.val ∧
      w = (if (off < s.owed_len) || (s.owed_up_len > 0#usize) then 0#u64
           else if s.arp_due < s.due then s.arp_due else s.due) ∧
      (∀ j < off.val,
        ∃ out, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j]? = some (.Nd out) ∧
          out.target_link = .Resolve)
  wake_spec : ∀ {s : ArrayLink} {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State},
    StateInv c s q →
    Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q →
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  quiescent_finished_of_pruned : ∀ {s : ArrayLink} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State},
    StateInv c s q →
    Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q →
    ∀ {w : U64}, linkLayer.wake s = ok w → w.val = U64.max →
    (∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) →
    (∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout) →
    (_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
    (_root_.Link.Calls.rfc c).Finished l
  rank_advance_le : ∀ (s : ArrayLink) (now' : U64),
    s.now.val ≤ now'.val → rank { s with now := now' } ≤ rank s
  rank_request_header_none_le : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} {s' : ArrayLink},
    StateInv c s q → fictionet_layer_link.Link.request_header Mem s = ok (none, s') →
    rank s' ≤ rank s
  wake_step_progress : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} (now : U64)
    (s' s'' : ArrayLink) (w : U64),
    StateInv c s q → TopExtra s q →
    linkLayer.prepare s now = ok (none, s') →
    linkTakes.pull s' now = ok (.Nothing, s'') →
    linkLayer.wake s' = ok w → w.val ≠ U64.max → max s.now.val now.val < U64.max / 2 →
    max s.now.val now.val < w.val ∧
      ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
            linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
          rank s3 < rank s')
  -- 2. From `LinkLayerNdWire`
  owed_len_of_spec : ∀ (owed : Owed),
    ∃ n, fictionet_layer_link.Link.owed_len_of Mem owed = ok n ∧
      60 ≤ n.val ∧ n.val ≤ 1514 ∧
      (∀ a, owed = .Arp a → n = MIN_FRAME) ∧
      (∀ out, owed = .Nd out → ∃ pl, ndwire.packet_len out = ok pl ∧ n.val = 14 + pl.val)
  owed_na_emit_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (ready : Usize) (outBuf : Slice U8),
    ready.val < s.owed_len.val →
    ∀ (out : ndwire.NdOut),
    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[ready.val]? = some (.Nd out) →
    out.target_link = .Known →
    (∀ t0 : U64, out.anycast_at = .At t0 → s.now.val ≤ t0.val + 1000) →
    (_root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧
        en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) →
    (∃ pl, ndwire.packet_len out = ok pl ∧ outBuf.val.length = 14 + pl.val) →
    ∃ s' outBuf' sol reply opts ip icmp r q',
      fictionet_layer_link.Link.pop_owed Mem s ready = ok (.Nd out, s') ∧
      (do
        let out1 ← write_header outBuf out.to s.address IPV6
        let (sl, back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
        let sl1 ← ndwire.write out s.address sl
        ok (back sl1)) = ok outBuf' ∧
      outBuf'.val.length = outBuf.val.length ∧
      _root_.Link.Calls.Step c q
        (.na s.now.val sol reply opts ip icmp r (outBuf'.val.map _root_.Link.ofWire)) q' ∧
      StateInv c s' q'
  nd_ready_len_spec : ∀ (s : ArrayLink) (now : U64), s.nd.own_len.val ≤ 4 →
    ∃ len dad ns src rs,
      discovery.Link.ready_dad Mem s now = ok dad ∧
      discovery.Link.ready_ns Mem s now = ok ns ∧
      nd.Nd.assigned_source Mem s.nd = ok src ∧
      discovery.Link.ready_rs Mem s now = ok rs ∧
      discovery.Link.nd_ready_len Mem s now = ok len ∧
      len.val ≤ 86 ∧
      (len.val = 0 ↔ dad.val = s.nd.own_len.val ∧ ns.val = 8 ∧ rs = false) ∧
      (dueBound s → now.val < s.due.val → len.val = 0)
  write_nd_ready_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q → ∀ (out : Slice U8) (len : Usize),
    discovery.Link.nd_ready_len Mem s s.now = ok len →
    0 < len.val → out.val.length = len.val →
    ∃ s' out' ev q',
      discovery.Link.write_nd_ready Mem s s.now out = ok (true, s', out') ∧
      out'.val.length = len.val ∧
      _root_.Link.Calls.Step c q ev q' ∧
      (_root_.Link.Calls.rfc c).below ev = [] ∧
      (_root_.Link.Calls.rfc c).above ev = [] ∧
      (_root_.Link.Calls.rfc c).up ev = [] ∧
      (_root_.Link.Calls.rfc c).down ev = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (_root_.Link.Calls.rfc c).time ev = some s.now.val ∧
      StateInv c s' q' ∧
      TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  header_v6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize),
    rq.next_hop = .V6 a →
    ∃ o, linkLayer.header s rq = ok o ∧
      (∀ hd, o = .Now hd →
        hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
        rq.bytes.val ≤ s.nd.link_mtu.val ∧
        (∃ toMac, Link.destination Mem s (.V6 a) = ok (some toMac)) ∧
        Link.stale_would_fill_active Mem s (.V6 a) = ok false) ∧
      (o = .Later →
        rq.bytes.val ≤ s.nd.link_mtu.val ∧
        ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
         (Link.destination Mem s (.V6 a) = ok none ∧
          let addr := core.num.U128.from_be_bytes a
          addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
          (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
            (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true))))) ∧
      (∀ f, o = .Never f →
        _root_.Link.Calls.Step c q
          (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) q)
  wrap_v6_eth_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize),
    rq.next_hop = .V6 a →
    ∀ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device),
    linkLayer.header s rq = ok (.Now hd) →
    ∀ (now : U64) (out : Slice U8),
    hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
    ∃ s1 out' r q1,
      linkLayer.wrap s now rq out = ok (s1, out') ∧
      out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      _root_.Link.Calls.Step c q
        (.send6 (max s.now.val now.val)
          ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
          (ip6Of (core.num.U128.from_be_bytes a)) r
          ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)) q1 ∧
      StateInv c s1 q1 ∧
      (TopExtra s q → TopExtra s1 q1) ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 (max s.now.val now.val))
  -- 3. From `LinkLayerNdCore`
  report_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (address : U128),
    ∃ rep, discovery.Link.report Mem s address = ok rep ∧
      rep.map readAddressReport = q.reportOf (bytes16 address)
  parameters_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∃ p, discovery.Link.parameters Mem s = ok p ∧
      readParameters p = q.nd.vars.parameters
  request_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q →
    ∀ (rq : fictionet_interface_packets.AddressRequest),
    linkApi.admits s (.Address rq) →
    ∃ s' es q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.request (readAddressRequest rq)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  confirm6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q →
    ∀ (cf : fictionet_interface_packets.Confirm),
    ∃ s' es q',
      discovery.Link.confirm6 Mem s s.now cf = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.confirm (readConfirm cf)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  timers_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q →
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      rank s' ≤ rank s
  prune_owed_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q →
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.owed_up_len = s.owed_up_len ∧
      rank s' ≤ rank s ∧
      -- Post-prune invariants on surviving `owed` entries:
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val ≤ t0.val + 1000) ∧
        (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
        (out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination))
  -- Quiet `prepare` non-overdue guarantee at `s'.now + 1` (when `pull` is also empty)
  prepare_none_not_overdue : ∀ {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} (now : U64),
    StateInv c s q → TopExtra s q →
    StateInv c s' q' →
    linkLayer.prepare s now = ok (none, s') →
    (∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
    CleanAt c s' q' s'.now.val →
    CleanAt c s' q' (s'.now.val + 1)
  resolve6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q → ∀ (addr : U128),
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧
      -- `header .Later` Busy/wake guarantee for IPv6:
      ∀ (a : Std.Array U8 16#usize), addr = core.num.U128.from_be_bytes a →
      ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
       (Link.destination Mem s (.V6 a) = ok none ∧
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true)))) →
      Machines.Calls.Busy linkTakes s' s'.now ∧
      ∀ s'', linkLayer.prepare s' s'.now = ok (none, s'') →
        ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max
  -- 4. From `LinkLayerEthArrive` + `LinkLayerNdRecv`
  arrive_dispatch_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → TopExtra s q →
    ∀ (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)),
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      s'.now.val = max s.now.val now.val ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) ∧
      ((es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = (match a with | .Up x => [readToIp x] | _ => [])) ∨
       (a = .Done ∧ Machines.Calls.Owes linkTakes s now ∧
        es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = []))

/-! ## Section 4: Proofs of all 8 `MeetsRfc` fields from `TopDeps` -/

/-- Helper: given any timed step `(s, q) → (s', q')` via `es` with `q'.arp.clock = max s.now.val now.val`,
append `flush_expired_clean` to produce `TopRel c s' (l ++ es_all) (h ++ xs)`, `At`, and `OnTime`. -/
theorem finish_topRel {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s s' : ArrayLink} {l es : List _root_.Link.Calls.Ev}
    {q q' : _root_.Link.Calls.State} {now : U64}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (inv : StateInv c s q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc c).down))
    (htime : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val))
    (inv' : StateInv c s' q') (hex' : TopExtra s' q')
    (hclk_eq : q'.arp.clock = max s.now.val now.val)
    (hclean : CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) :
    ∃ es_all q_fin,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_all q_fin ∧
      TopRel c s' (l ++ es_all) (h ++ xs) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_all ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_all
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      StateInv c s' q_fin ∧ TopExtra s' q_fin ∧
      (∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2 + c.station.timeout) ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q_fin (max s.now.val now.val)) := by
  obtain ⟨esf, qf, hrunf, hsilf, hclkf, invf, hfreshf, hexf, hcleanf⟩ := flush_expired_clean inv'
  have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es ++ esf) qf :=
    runs_append hrun_es hrunf
  have hkept_all : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ (es ++ esf)) (h ++ xs) := by
    apply kept_extend hrun hrun_all hkept
    · rw [List.flatMap_append, hb, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).1), List.append_nil]
    · rw [List.flatMap_append, ha, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.1), List.append_nil]
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.2.1), List.append_nil]
      exact hu
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.2.2.1), List.append_nil]
      exact hd
  have hclk := clock_eq_max hrun inv now
  have hat_all : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) (es ++ esf) := by
    rw [hclk]
    apply at_of_time_eq
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact htime e h1
    · exact Or.inr (by rw [(hsilf e h2).2.2.2.2, hclk_eq])
  have hclean_all : CleanAt c s q (max s.now.val now.val) → CleanAt c s' qf (max s.now.val now.val) :=
    fun hcl => hcleanf (max s.now.val now.val) (le_of_eq hclk_eq) (hclean hcl)
  have hon_all : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (es ++ esf)
      ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    rw [hclk]
    exact deps.onTime_of_stateInv hrun hrun_all inv invf (le_max_left _ _)
      (by rw [hclkf, hclk_eq]) hclean_all
  exact ⟨es ++ esf, qf, hrun_all,
    ⟨qf, runs_append hrun hrun_all, hkept_all, invf, hexf hex', hfreshf⟩,
    hat_all, hon_all, invf, hexf hex', hfreshf, hclean_all⟩

/-- `prepare s now` equals `prepare s s.now` whenever `now ≤ s.now`. -/
theorem prepare_eq_at_now (s : ArrayLink) (now : U64) (hle : now.val ≤ s.now.val) :
    linkLayer.prepare s now = linkLayer.prepare s s.now := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_spec, advance_spec]
  have h1 : ¬ (now > s.now) := fun h => by
    have : s.now.val < now.val := by scalar_tac
    omega
  have h2 : ¬ (s.now > s.now) := fun h => by
    have : s.now.val < s.now.val := by scalar_tac
    omega
  simp only [h1, h2, ↓reduceIte]

/-- `linkTakes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken (s : ArrayLink) (now : U64) (s' : ArrayLink) :
    linkTakes.pull s now ≠ ok (.Taken, s') := by
  intro h
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at h
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; cases h.1
  · unfold fictionet_layer_link.Link.pull_owed at h
    rw [advance_spec, Std.bind_ok] at h
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    change (do let self2 ← (if s1.due.val ≤ s1.now.val then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at h
    cases htm : (if s1.due.val ≤ s1.now.val then discovery.Link.timers Mem s1 s1.now else ok s1) with
    | vis _ _ => simp [htm] at h
    | div => simp [htm] at h
    | ret s2 =>
      simp only [htm, bind_tc_ok, Std.bind_ok] at h
      split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · cases hi : Array.index_usize s2.owed_up s2.owed_up_start with
        | vis _ _ => simp [hi] at h
        | div => simp [hi] at h
        | ret item =>
          simp only [hi, bind_tc_ok, Std.bind_ok] at h
          cases ha : after s2.owed_up_start OWED_UP with
          | vis _ _ => simp [ha] at h
          | div => simp [ha] at h
          | ret i =>
            simp only [ha, bind_tc_ok, Std.bind_ok] at h
            cases hs : s2.owed_up_len - 1#usize with
            | vis _ _ => simp [hs] at h
            | div => simp [hs] at h
            | ret i1 =>
              simp only [hs, bind_tc_ok, Std.bind_ok] at h
              cases item with
              | Address _ => rw [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | Parameters _ => rw [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | Unreachable hop =>
                simp only [lift, bind_tc_ok, Std.bind_ok] at h
                cases hix : core.array.Array.index
                    (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
                    EMPTY_PACKET () with
                | vis _ _ => simp [hix] at h
                | div => simp [hix] at h
                | ret sl => simp only [hix, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at h; cases h.1

/-- `pull_owed` executes cleanly, pops `owed_up` when non-empty (emitting `Step.up`), and preserves
`StateInv`, `TopExtra`, and `CleanAt`. -/
theorem pull_owed_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hex : TopExtra s q) (now : U64) :
    ∃ p s' es q',
      fictionet_layer_link.Link.pull_owed Mem s now = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = (match p with | .Up x => [readToIp x] | _ => []) ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      StateInv c s' q' ∧ TopExtra s' q' ∧
      s'.now.val = max s.now.val now.val ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) ∧
      (p = .Nothing → deps.rank s' ≤ deps.rank s) := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hex1 : TopExtra s1 q1 := topExtra_with_missedDeadline (topExtra_tick hex now1 hle) m_tick
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  -- Step 2: optional `timers`
  obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hclean2, hs2_now, hrank2⟩ :
      ∃ s2 es2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 ∧
        es2.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s2 q2 ∧ TopExtra s2 q2 ∧
        (CleanAt c s1 q1 now1.val → CleanAt c s2 q2 now1.val) ∧
        s2.now = now1 ∧
        deps.rank s2 ≤ deps.rank s1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2,
        hs2n, -, -, -, -, -, -, hrk2⟩ := deps.timers_spec inv1 hex1
      exact ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2, hs2n, hrk2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hex1, id, rfl, le_refl _⟩
  have hrank_le : deps.rank s2 ≤ deps.rank s :=
    Nat.le_trans hrank2 (deps.rank_advance_le s now1 hle)
  have hpo_step : fictionet_layer_link.Link.pull_owed Mem s now =
      (if s2.owed_up_len = 0#usize then ok (fictionet_core.layer.Pulled.Nothing, s2)
       else do
         let item ← Array.index_usize s2.owed_up s2.owed_up_start
         let i ← after s2.owed_up_start OWED_UP
         let i1 ← s2.owed_up_len - 1#usize
         match item with
         | OwedUp.Address report => ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Address report), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Parameters params => ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Parameters params), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Unreachable hop => do
           let a ← lift (core.num.U128.to_be_bytes hop)
           let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
           ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable { next_hop := .V6 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })) := by
    unfold fictionet_layer_link.Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only [s1] at htm
    rw [htm, Std.bind_ok]; rfl
  by_cases h0 : s2.owed_up_len = 0#usize
  · refine ⟨.Nothing, s2, .tick now1.val :: es2, q2, ?_, Or.inl rfl,
      runs_append hrun1 hrun2,
      by simp only [List.flatMap_cons, hb2]; rfl,
      by simp only [List.flatMap_cons, ha2]; rfl,
      by simp only [List.flatMap_cons, hu2]; rfl,
      by simp only [List.flatMap_cons, hd2]; rfl,
      ?_, inv2, hex2,
      by rw [hs2_now, hnow1_val],
      fun hcl => by rw [← hnow1_val]; exact hclean2 (hclean1 hcl), fun _ => hrank_le⟩
    · rw [hpo_step, ite_eq_left_of_eq_true _ _ (eq_true h0)]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [hnow1_val] using ht2 e he'
  · have hpos : 0 < s2.owed_up_len.val := by
      have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    have hst_lt : s2.owed_up_start.val < 16 := inv2.owed_up_start_lt
    have howed_up_16 : OWED_UP.val = 16 := by simp [OWED_UP]
    obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec s2.owed_up s2.owed_up_start (by scalar_tac))
    obtain ⟨nxt, hnxt, hnxt_v⟩ := after_spec s2.owed_up_start OWED_UP
      (by omega) (by scalar_tac)
    obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
    let s3 : ArrayLink := { s2 with owed_up_start := nxt, owed_up_len := len1 }
    -- Show `ringElems s2.owed_up ... = item :: ringElems s3.owed_up ...`
    have hring_pop :
        ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 16 =
          item :: ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 16 := by
      have hl_eq : s2.owed_up_len.val = len1.val + 1 := by scalar_tac
      have hst_mod : s2.owed_up_start.val % 16 = s2.owed_up_start.val := Nat.mod_eq_of_lt hst_lt
      have hnxt_eq : nxt.val = (s2.owed_up_start.val + 1) % 16 := by rw [hnxt_v, howed_up_16]
      rw [hl_eq, ringElems_pop s2.owed_up.val s2.owed_up_start.val len1.val 16 (by omega)]
      simp only [s3, hnxt_eq, hst_mod]
      congr 1
      rw [LinkStationSend.getD_eq _ _ _ (by rw [s2.owed_up.property]; exact hst_lt)]
      exact hitem_v.symm
    have hq2_up : q2.nd.owedUp = readOwedUp item ::
        (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 16).map readOwedUp := by
      rw [inv2.owed_up_eq, hring_pop, List.map_cons]
    let q3 : _root_.Link.Calls.State :=
      { q2 with nd := { q2.nd with owedUp :=
          (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 16).map readOwedUp } }
    have hstep3 : _root_.Link.Calls.Step c q2 (.up (readOwedUp item)) q3 :=
      ⟨[], _, hq2_up, rfl⟩
    have inv3 : StateInv c s3 q3 :=
      { inv2 with
        owed_up_start_lt := by simp [s3, hnxt_v, howed_up_16]; exact Nat.mod_lt _ (by omega)
        owed_up_len_le := by have := inv2.owed_up_len_le; simp [s3]; scalar_tac
        owed_up_eq := rfl
        owed_nd_rel := by
          obtain ⟨dr, lv, hp, hd, hl⟩ := inv2.owed_nd_rel
          exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h =>
            by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q3] using h⟩ }
    have hex3 : TopExtra s3 q3 := hex2
    have hclean3 : CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val := by
      intro hcl
      obtain ⟨hnm, hnod, lv, hp, hl⟩ := hcl
      exact ⟨hnm, hnod, lv, hp, hl.imp fun _ _ h =>
        by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q3] using h⟩
    have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        ((.tick now1.val :: es2) ++ [.up (readOwedUp item)]) q3 :=
      runs_append (runs_append hrun1 hrun2) (runs_single hstep3)
    -- Dispatch on `item : OwedUp`
    cases hitem_case : item with
    | Address rep =>
      refine ⟨.Up (.Address rep), s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3,
        ?_, Or.inr ⟨.Address rep, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hex3,
        by change s2.now.val = _; rw [hs2_now, hnow1_val],
        fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
        fun h => by cases h⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, hnxt, hlen1, hitem_case, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hitem_case, readOwedUp, readToIp]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl
    | Parameters par =>
      refine ⟨.Up (.Parameters par), s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3,
        ?_, Or.inr ⟨.Parameters par, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hex3,
        by change s2.now.val = _; rw [hs2_now, hnow1_val],
        fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
        fun h => by cases h⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, hnxt, hlen1, hitem_case, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hitem_case, readOwedUp, readToIp]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl
    | Unreachable hop =>
      obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok sl :=
        ⟨EMPTY_PACKET.to_slice, rfl⟩
      let x : fictionet_interface_packets.ToIp (Slice U8) :=
        .Unreachable { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := sl }
      have hread_x : readToIp x = readOwedUp item := by
        simp only [x, hitem_case, readToIp, readOwedUp, readAddress, bytes16]
        congr 1
        rw [CodecMeaning.u128_to_be_bytes]
      refine ⟨.Up x, s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3,
        ?_, Or.inr ⟨x, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hex3,
        by change s2.now.val = _; rw [hs2_now, hnow1_val],
        fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
        fun h => by cases h⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, hnxt, hlen1, hitem_case, lift, hsl, x, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hread_x]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl

/-- `MeetsRfc.pull` for `ArrayLink`. -/
theorem link_pull_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      TopRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        TopRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv, hex, hfresh⟩,
      by simp [Machines.Rfc.At], fun hrec => by simpa using hrec, fun _ hc => by cases hc⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
  · obtain ⟨p, s', es, q', hpo, hp_cases, hrun_es, hb, ha, hu, hd, htime, inv', hex', hs'_now, hclean, -⟩ :=
      pull_owed_spec deps inv hex now
    have hpull : linkTakes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
      exact hpo
    have hclk_q' : q'.arp.clock = max s.now.val now.val := by
      rw [inv'.clock_eq, hs'_now]
    obtain ⟨es_all, qf, hrun_all, hrel', hat, hon, invf, hexf, hfreshf, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es
        (xs := Machines.Calls.pulled p)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using hb)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using ha)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hex' hclk_q' hclean
    refine ⟨p, s', es_all, hpull, hrel', hat, hon, ?_⟩
    intro x hp_up why _
    subst hp_up
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel'
    obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
    have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
      runs_single hst_t
    have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
        (l ++ es_all ++ [.station .taken]) (h ++ [.up (.record x), .above (.refusal why)]) := by
      have hxs : h ++ [.up (.record x), .above (.refusal why)] =
          (h ++ Machines.Calls.pulled (.Up x)) ++ [.above (.refusal why)] := by
        simp [Machines.Calls.pulled, List.append_assoc]
      rw [hxs]
      exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
        (by simp [Machines.Calls.tookAbove, hat', linkReading])
        (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
    have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
        ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
      rw [clock_eq_max hrun_r inv_r now]
      exact deps.onTime_of_stateInv hrun_r hrun_t inv_r inv_r (le_max_left _ _)
        (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
    exact ⟨s', [.station .taken], href,
      ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hex_r, hfresh_r⟩,
      at_of_time_eq (by simp [htt]), hon'⟩

/-- `MeetsRfc.arrive` for `ArrayLink`. -/
theorem link_arrive_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (hrel : TopRel c s l h) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, TopRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (TopRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          TopRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ Machines.Calls.Owes linkTakes s now ∧
        ∃ es, TopRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  obtain ⟨a, s', es, q', harr, ha_cases, hrun_es, ha, hd, htime, inv', hex', hnow_eq, hclean, hbranch⟩ :=
    deps.arrive_dispatch_spec inv hex now below
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val now.val := by
    rw [inv'.clock_eq, hnow_eq]
  refine ⟨a, s', harr, hhands, ?_⟩
  rcases hbranch with ⟨hb, hu⟩ | ⟨rfl, howes, hb, hu⟩
  · left
    obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es
        (xs := .below below :: Machines.Calls.answer a)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using ha)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hex' hclk_q' hclean
    refine ⟨es_all, hrel', hat, hon, ?_, ?_⟩
    · intro hheld; rcases ha_cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel'
      obtain ⟨href, hst_t, hbt, hat', hut, hdt, htt, -⟩ := refused_spec inv_r now why
      have hrun_t : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [.station .taken] q_r :=
        runs_single hst_t
      have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading
          (l ++ es_all ++ [.station .taken])
          (h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)]) := by
        have hxs : h ++ .below below :: Machines.Calls.answer (.Up x) ++ [.above (.refusal why)] =
            (h ++ .below below :: Machines.Calls.answer (.Up x)) ++ [.above (.refusal why)] := by
          simp [List.append_assoc]
        rw [hxs]
        exact kept_extend hrun_r hrun_t hkept_r (by simp [Machines.Calls.tookBelow, hbt])
          (by simp [Machines.Calls.tookAbove, hat', linkReading])
          (by simp [Machines.Calls.ups, hut]) (by simp [Machines.Calls.downs, hdt])
      have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [.station .taken]
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
        rw [clock_eq_max hrun_r inv_r now]
        exact deps.onTime_of_stateInv hrun_r hrun_t inv_r inv_r (le_max_left _ _)
          (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
      exact ⟨s', [.station .taken], href,
        ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hex_r, hfresh_r⟩,
        at_of_time_eq (by simp [htt]), hon'⟩
  · right
    obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es
        (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using ha)
        (by rw [hu]; exact .nil)
        (by rw [hd]; exact .nil)
        htime inv' hex' hclk_q' hclean
    exact ⟨rfl, howes, es_all, hrel', hat, hon⟩

/-- `MeetsRfc.call` for `ArrayLink` (all 5 `LinkCall` constructors). -/
theorem link_call_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (call : fictionet_interface_packets.LinkCall)
    (hadm : linkApi.admits s call) (hrel : TopRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  have hclk := clock_eq_max hrun inv now
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hex1 : TopExtra s1 q1 := topExtra_with_missedDeadline (topExtra_tick hex now1 hle) m_tick
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  have hadm1 : linkApi.admits s1 call := by
    cases call with
    | Address4 r => cases r <;> exact hadm
    | Address r => cases r <;> exact hadm
    | Confirm _ | Report _ | Parameters => trivial
  -- Dispatch on `call`
  cases call with
  | Address4 rq =>
    obtain ⟨s2, q2, haddr4, hstep2, inv2⟩ := address4_spec inv1 rq hadm1
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address4 rq) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← fictionet_layer_link.Link.address4 Mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [haddr4, bind_tc_ok]
    have hs2_fields : s2.nd = s1.nd ∧ s2.now = s1.now ∧ s2.address = s1.address ∧
        s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len := by
      cases rq with
      | Install a =>
        unfold fictionet_layer_link.Link.address4 at haddr4
        dsimp only at haddr4
        rw [ours_spec s1 a inv1.addrs4_len, Std.bind_ok] at haddr4
        by_cases hm : a ∈ s1.addresses.val.take s1.addresses_len.val
        · simp only [hm, decide_true, ↓reduceIte, ok.injEq] at haddr4; subst haddr4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, mem_addrs_mut, array_as_mut_eq, Std.bind_ok] at haddr4
          have hlt4 : s1.addresses_len.val < 4 := by
            rcases hadm1 with ⟨i, hi, hg⟩ | hlt
            · exfalso; apply hm
              rw [← List.getElem?_take_of_lt hi] at hg; exact List.mem_of_getElem? hg
            · exact hlt
          have hlt : s1.addresses_len < s1.addresses.to_slice.len := by
            simp [Slice.len, Slice.length, Array.val_to_slice, s1.addresses.property]; scalar_tac
          change (if s1.addresses_len < s1.addresses.to_slice.len then do let places1 ← s1.addresses.to_slice.update s1.addresses_len a; let i1 ← s1.addresses_len + 1#usize; let i2 ← fictionet_layer_link.Link.next_arp Mem { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1 }; ok { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1, arp_due := i2 } else ok { s1 with addresses := arrayMutBack s1.addresses s1.addresses.to_slice }) = ok s2 at haddr4
          rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at haddr4
          obtain ⟨pl1, hpl1, -⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s1.addresses.to_slice s1.addresses_len a
              (by simp [Slice.length, Array.val_to_slice, s1.addresses.property]; exact hlt4))
          obtain ⟨nl, hnl, -⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := s1.addresses_len) (y := 1#usize) (by scalar_tac))
          simp only [hpl1, hnl, bind_tc_ok, Std.bind_ok] at haddr4
          let s_tmp : ArrayLink := { s1 with addresses := arrayMutBack s1.addresses pl1, addresses_len := nl }
          obtain ⟨due, hdue, -, -⟩ := next_arp_spec s_tmp
          change (do let due ← fictionet_layer_link.Link.next_arp Mem s_tmp; ok { s_tmp with arp_due := due }) = ok s2 at haddr4
          simp only [hdue, bind_tc_ok, Std.bind_ok, ok.injEq] at haddr4; subst haddr4
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Withdraw a =>
        unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4 at haddr4
        dsimp only at haddr4
        obtain ⟨at', hat', hat'_le, -, -⟩ := place4_spec s1 a inv1.addrs4_len
        rw [hat', Std.bind_ok] at haddr4
        by_cases heq : at' = s1.addresses_len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ok.injEq] at haddr4; subst haddr4
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [heq, ↓reduceIte, mem_addrs_mut, array_as_mut_eq, Std.bind_ok] at haddr4
          have hat'_lt : at'.val < s1.addresses_len.val := by
            have : at'.val ≠ s1.addresses_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
          obtain ⟨pl1, hpl1, hpl1_len, -⟩ := withdraw4_loop_spec s1.addresses_len inv1.addrs4_len
            (s1.addresses_len.val - 1 - at'.val) s1.addresses.to_slice at'
            (by simp [Slice.length, Array.val_to_slice, s1.addresses.property]) hat'_lt rfl
          change (do let places1 ← fictionet_layer_link.Link.withdraw4_loop s1.addresses_len at' s1.addresses.to_slice; let i ← s1.addresses_len - 1#usize; let places2 ← places1.update i 0#u32; let i1 ← fictionet_layer_link.Link.next_arp Mem { s1 with addresses := arrayMutBack s1.addresses places2, addresses_len := i }; ok { s1 with addresses := arrayMutBack s1.addresses places2, addresses_len := i, arp_due := i1 }) = ok s2 at haddr4
          simp only [hpl1, bind_tc_ok, Std.bind_ok] at haddr4
          have hpos : 0 < s1.addresses_len.val := by omega
          obtain ⟨nl, hnl, hnlv⟩ := LinkStationSend.ok_of_spec
            (Usize.sub_spec (x := s1.addresses_len) (y := 1#usize) (by scalar_tac))
          simp only [hnl, bind_tc_ok, Std.bind_ok] at haddr4
          obtain ⟨pl2, hpl2, -⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec pl1 nl 0#u32 (by
              have := inv1.addrs4_len; have h1v : (1#usize).val = 1 := rfl; simp [Slice.length, hpl1_len]; omega))
          simp only [hpl2, bind_tc_ok, Std.bind_ok] at haddr4
          let s_tmp : ArrayLink := { s1 with addresses := arrayMutBack s1.addresses pl2, addresses_len := nl }
          obtain ⟨due, hdue, -, -⟩ := next_arp_spec s_tmp
          change (do let due ← fictionet_layer_link.Link.next_arp Mem s_tmp; ok { s_tmp with arp_due := due }) = ok s2 at haddr4
          simp only [hdue, bind_tc_ok, Std.bind_ok, ok.injEq] at haddr4; subst haddr4
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hq2_nd : q2.nd = q1.nd ∧ q2.arp = q1.arp := by
      cases rq with
      | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hstep2; subst hstep2; split <;> exact ⟨rfl, rfl⟩
      | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hstep2; subst hstep2; exact ⟨rfl, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .address4 (readAddress4Request rq)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 :=
      .snoc hrun1 hstep2
    have hex2 : TopExtra s2 q2 :=
      ⟨fun i hi o ho ht => by rw [hs2_fields.1] at hi ho; exact hex1.1 i hi o ho ht,
       fun h0 hne a ha => by rw [hs2_fields.1] at h0 hne; rw [hs2_fields.2.1]; rw [hq2_nd.1] at ha; exact hex1.2 h0 hne a ha⟩
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv2 hex2 (by rw [hq2_nd.2]; exact hnow1_val)
        (fun hcl => by
          have hcl1 := hclean1 hcl
          rw [← hnow1_val]
          exact cleanAt_of_nd_eq hcl1 (by rw [hq2_nd.2])
            (by rw [hq2_nd.1]; exact nd_with_missed_false hcl1.1)
            (by rw [hq2_nd.1]; exact hcl1.1) hs2_fields.2.2.1
            (by rw [hs2_fields.2.2.2.1, hs2_fields.2.2.2.2.1, hs2_fields.2.2.2.2.2]))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Address rq =>
    obtain ⟨s2, es2, q2, hreq, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2⟩ :=
      deps.request_spec inv1 hex1 rq hadm1
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Address rq) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.request Mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hreq, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    have hclk_q2 : q2.arp.clock = max s.now.val now.val := by
      have h1 := runs_clock_eq_latest (runs_append hrun hrun_es)
      have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c) (at_of_time_eq htime_es)
      rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun, inv.clock_eq] at h1
      have hge : max s.now.val now.val ≤ (_root_.Link.Calls.rfc c).latest es := by
        dsimp only [es]; rw [Machines.Calls.latest_append]
        have ht : (_root_.Link.Calls.rfc c).latest [.tick now1.val] = max s.now.val now.val := by
          simp [Machines.Rfc.latest, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]
        rw [ht]; exact le_max_left _ _
      rcases hlat with h2 | h2
      · omega
      · simp [es] at h2
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hex2 hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Confirm cf =>
    obtain ⟨s2, es2, q2, hcf, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2⟩ :=
      deps.confirm6_spec inv1 hex1 cf
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s2) := by
      change fictionet_layer_link.Link.call Mem s now (.Confirm cf) = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 Mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hcf, bind_tc_ok]
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    have hclk_q2 : q2.arp.clock = max s.now.val now.val := by
      have h1 := runs_clock_eq_latest (runs_append hrun hrun_es)
      have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c) (at_of_time_eq htime_es)
      rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun, inv.clock_eq] at h1
      have hge : max s.now.val now.val ≤ (_root_.Link.Calls.rfc c).latest es := by
        dsimp only [es]; rw [Machines.Calls.latest_append]
        have ht : (_root_.Link.Calls.rfc c).latest [.tick now1.val] = max s.now.val now.val := by
          simp [Machines.Rfc.latest, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]
        rw [ht]; exact le_max_left _ _
      rcases hlat with h2 | h2
      · omega
      · simp [es] at h2
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hex2 hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Report addr =>
    obtain ⟨rep, hrep, hrep_eq⟩ := deps.report_spec inv1 addr
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) (rep.map readAddressReport)) q1 :=
      ⟨hrep_eq, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryReport (bytes16 addr) (rep.map readAddressReport)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simp at he'; subst he'; exact Or.inl rfl
    cases hrep_c : rep with
    | none =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
        finish_topRel deps hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hex1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Unreported, s1, es_all, hcall, hrel', hat, hon⟩
    | some r =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Reported r, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
        finish_topRel deps hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer (.Reported r))])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hex1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Reported r, s1, es_all, hcall, hrel', hat, hon⟩
  | Parameters =>
    obtain ⟨p, hp, hp_eq⟩ := deps.parameters_spec inv1
    have hstep2 : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨hp_eq, rfl⟩
    let es : List _root_.Link.Calls.Ev := [.tick now1.val, .queryParameters (readParameters p)]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 :=
      .snoc hrun1 hstep2
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change fictionet_layer_link.Link.call Mem s now .Parameters = _
      unfold fictionet_layer_link.Link.call
      rw [advance_spec, Std.bind_ok]
      change (do let lp ← discovery.Link.parameters Mem s1; ok (fictionet_interface_packets.LinkAnswer.Parameters lp, s1)) = _
      rw [hp, bind_tc_ok]
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv1 hex1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
    exact ⟨.Parameters p, s1, es_all, hcall, hrel', hat, hon⟩

/-- `MeetsRfc.want` for `ArrayLink`. -/
theorem link_want_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (hrel : TopRel c s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
    have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hex1 : TopExtra s1 q1 := topExtra_with_missedDeadline (topExtra_tick hex now1 hle) m_tick
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  cases hhop : rq.next_hop with
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2, hres, hs2_f, inv2, -⟩ := resolve4_spec inv1 addr
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [inv.medium]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, hhop, lift]
      have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
        have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
      change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact hres
    have hex2 : TopExtra s2 q1 := by rw [hs2_f]; exact hex1
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun1 (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        inv2 hex2 hnow1_val
        (fun hcl => by rw [← hnow1_val, hs2_f]; exact hclean1 hcl)
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩
  | V6 a =>
    let addr := core.num.U128.from_be_bytes a
    obtain ⟨s2, es2, q2, hres6, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2, hs2_now, -⟩ :=
      deps.resolve6_spec inv1 hex1 addr
    have hwant : linkLayer.want s now rq = ok s2 := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [inv.medium]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, hhop, lift]
      have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
        have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
      change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 } now1 addr) = ok s2
      simp only [Bool.false_eq_true, ↓reduceIte, hs_m]; exact hres6
    let es := [.tick now1.val] ++ es2
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q2 := runs_append hrun1 hrun2
    have htime_es : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [s1, hnow1_val] using ht2 e he'
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun_es (now := now) (xs := [])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hu2, List.nil_append, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp]; exact .nil)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hex2 (by rw [inv2.clock_eq, hs2_now, hnow1_val])
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩

/-! ### Unconditional `now` monotonicity for `Link.prepare` (no `StateInv` required) -/

private theorem bind_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h
  | ret x => exact ⟨x, rfl, by simpa [hm] using h⟩

private theorem bind_pair_ok_elim {α₁ α₂ β : Type} {m : Result (α₁ × α₂)} {f : α₁ → α₂ → Result β} {y : β}
    (h : (do let (a, b) ← m; f a b) = ok y) : ∃ a b, m = ok (a, b) ∧ f a b = ok y := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_elim h
  exact ⟨a, b, hm, hf⟩

private abbrev LinkTuple17 :=
  Medium × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array Neighbour 8#usize × U64 × ArrayNd × Std.Array Owed 8#usize ×
    Usize × Usize × Std.Array OwedUp 16#usize × Usize × Usize × U64 × U64 × When × U64

private abbrev LinkTuple38 :=
  Medium × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array Neighbour 8#usize × U64 × Std.Array nd.Own 4#usize × Usize ×
    Std.Array nd.Neighbour6 8#usize × Std.Array nd.Router6 2#usize × U64 × U64 × U64 ×
    U8 × U32 × U8 × nd.Loopback × U8 × U64 × U64 × U64 × Std.Array nd.Dest6 8#usize ×
    nd.Enabled × U64 × U64 × When × When × Usize × Std.Array Owed 8#usize × Usize ×
    Usize × Std.Array OwedUp 16#usize × Usize × Usize × U64 × U64 × When × U64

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

private theorem result_admissible_ok {α : Type} (P : α → Prop) :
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

private theorem owe_up_now_eq {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : s'.now = s.now := by
  unfold Link.owe_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem pop_owed_now_eq {s s' : ArrayLink} {off : Usize} {item : Owed}
    (h : Link.pop_owed Mem s off = ok (item, s')) : s'.now = s.now := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem schedule_now_eq {s s' : ArrayLink} {at' : U64}
    (h : Link.schedule Mem s at' = ok s') : s'.now = s.now := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h])

private theorem note_ns_evicted_now_eq {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : s'.now = s.now := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]

private theorem remove_router_now_eq {s s' : ArrayLink} {r : U128}
    (h : discovery.Link.remove_router Mem s r = ok s') : s'.now = s.now := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]

private theorem drop_owed_na_to_now_eq {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') : s'.now = s.now := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res),
      discovery.Link.drop_owed_na_to_loop Mem st dst size k = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨drop_it, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        exact (ih st1 k res hres).trans (pop_owed_now_eq hpop)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]; exact hn

private theorem resolve_owed_na_now_eq {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') : s'.now = s.now := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize) (res),
      discovery.Link.resolve_owed_na_loop Mem st now dst link size k = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now))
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
        · obtain ⟨_, expired, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            exact (ih st1 k res hres).trans (pop_owed_now_eq hpop)
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have h' := ih _ k1 res hres
            exact h'
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have hn := hloop en.link (Slice.len sl) s 0#usize res hlp
    rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, now_v, _, _, _⟩
    rw [← ok.injEq.mp h]; exact hn

private theorem finish_apply6_now_eq {s s' : ArrayLink} {now : U64} {at' : Usize} {pl : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' pl = ok s') : s'.now = s.now := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _, _, _, _, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hsc1, h⟩ := bind_ok_elim h
  obtain ⟨b1, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now := by simpa using schedule_now_eq hsc1
  have h2 : s2.now = s1.now := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_now_eq hs2
  exact (resolve_owed_na_now_eq h).trans (h2.trans h1)

private theorem apply6_now_eq {s s' : ArrayLink} {now : U64} {addr : U128}
    {after1 : Option nd.Entry} {act : nd.Actions} {conf : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now addr after1 act conf = ok s') : s'.now = s.now := by
  unfold discovery.Link.apply6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now := by
    split at hs1
    · exact remove_router_now_eq hs1
    · rw [ok.injEq] at hs1; rw [← hs1]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.now = s1.now := by
    split at hs2
    · obtain ⟨⟨_, s3⟩, how, hs2⟩ := bind_ok_elim hs2
      exact (drop_owed_na_to_now_eq hs2).trans (owe_up_now_eq how)
    · rw [ok.injEq] at hs2; rw [← hs2]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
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
      exact (note_ns_evicted_now_eq hne).trans (h2.trans h1)
    · rw [ok.injEq] at h; rw [← h]; exact h2.trans h1
  | some en =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have hstep : ∀ (s3 : ArrayLink) (h3 : s3.now = s2.now) (at_i : Usize),
        (∀ (b2 : Bool) (last_ns : When) (want_ns : nd.Solicit) (b3 : Bool)
           (want_ns1 : nd.Solicit) (b4 : Bool) (r : nd.Reach) (b5 b6 : Bool)
           (s4 : ArrayLink) (i1 i2 : U64) (i3 : U8),
           (s4.now = s3.now) →
           discovery.Link.finish_apply6 Mem s4 now at_i
             { address := addr, entry := en, since := i1, deadline := i2, sent := i3, want_ns := want_ns1, last_ns } = ok s' →
           s'.now = s.now) := fun s3 h3 _ _ _ _ _ _ _ _ _ _ s4 _ _ _ h4 hf =>
      (finish_apply6_now_eq hf).trans (h4.trans (h3.trans (h2.trans h1)))
    have hs4_now : ∀ (s3 : ArrayLink) (cond : Bool) (r : nd.Reach) (before : nd.Neighbour6)
        (b2 : Bool) (cond0 : Bool) (s4 : ArrayLink) (i1 i2 : U64) (i3 : U8),
        (if cond then do
          let i4 ← if cond0 then ok 0#u8 else ok before.sent
          let (l, i5) ← match r with
            | nd.Reach.Incomplete => ok (s3, core.num.U64.MAX)
            | nd.Reach.Reachable => do let i6 ← lift (core.num.U64.saturating_add now s3.nd.reachable_ms); let i7 ← discovery.active_at i6; ok (s3, i7)
            | nd.Reach.Stale => ok (s3, core.num.U64.MAX)
            | nd.Reach.Delay => do let i6 ← lift (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS); let i7 ← discovery.active_at i6; ok (s3, i7)
            | nd.Reach.Probe => ok (s3, core.num.U64.MAX)
          ok (l, now, i5, i4)
        else ok (s3, before.since, before.deadline, before.sent)) = ok (s4, i1, i2, i3) →
        s4.now = s3.now := by
      intro s3 cond r before b2 cond0 s4 i1 i2 i3 hs4
      split at hs4
      · obtain ⟨_, -, hs4_1⟩ := bind_ok_elim hs4
        obtain ⟨l, _, hl, hs4_2⟩ := bind_pair_ok_elim hs4_1
        rw [ok.injEq, Prod.mk.injEq] at hs4_2
        cases r <;> dsimp only at hl
        · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hs4_2.1, ← hl.1]
        · obtain ⟨_, -, hl⟩ := bind_ok_elim hl; obtain ⟨_, -, hl⟩ := bind_ok_elim hl
          rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hs4_2.1, ← hl.1]
        · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hs4_2.1, ← hl.1]
        · obtain ⟨_, -, hl⟩ := bind_ok_elim hl; obtain ⟨_, -, hl⟩ := bind_ok_elim hl
          rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hs4_2.1, ← hl.1]
        · rw [ok.injEq, Prod.mk.injEq] at hl; rw [← hs4_2.1, ← hl.1]
      · rw [ok.injEq, Prod.mk.injEq] at hs4; rw [← hs4.1]
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact h2.trans h1
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨before, -, h⟩ := bind_ok_elim h
        obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
        have h3 : s3.now = s2.now := by
          split at hs3
          · exact note_ns_evicted_now_eq hs3
          · rw [ok.injEq] at hs3; rw [← hs3]
        obtain ⟨b2, -, h⟩ := bind_ok_elim h
        obtain ⟨last_ns, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨want_ns, b3⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨want_ns1, -, h⟩ := bind_ok_elim h
        obtain ⟨b4, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨r, b5⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨b6, -, h⟩ := bind_ok_elim h
        obtain ⟨⟨s4, i1, i2, i3⟩, hs4, h⟩ := bind_ok_elim h
        exact hstep s3 h3 _ b2 last_ns want_ns b3 want_ns1 b4 r b5 b6 s4 i1 i2 i3
          (hs4_now s3 _ r before b2 _ s4 i1 i2 i3 hs4) h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨before, -, h⟩ := bind_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : s3.now = s2.now := by
        split at hs3
        · exact note_ns_evicted_now_eq hs3
        · rw [ok.injEq] at hs3; rw [← hs3]
      obtain ⟨b2, -, h⟩ := bind_ok_elim h
      obtain ⟨last_ns, -, h⟩ := bind_ok_elim h
      obtain ⟨⟨want_ns, b3⟩, -, h⟩ := bind_ok_elim h
      obtain ⟨want_ns1, -, h⟩ := bind_ok_elim h
      obtain ⟨b4, -, h⟩ := bind_ok_elim h
      obtain ⟨⟨r, b5⟩, -, h⟩ := bind_ok_elim h
      obtain ⟨b6, -, h⟩ := bind_ok_elim h
      obtain ⟨⟨s4, i1, i2, i3⟩, hs4, h⟩ := bind_ok_elim h
      exact hstep s3 h3 _ b2 last_ns want_ns b3 want_ns1 b4 r b5 b6 s4 i1 i2 i3
        (hs4_now s3 _ r before b2 _ s4 i1 i2 i3 hs4) h

private theorem dad_timer_now_eq {s s' : ArrayLink} {now : U64} {at' : Usize}
    (h : discovery.Link.dad_timer Mem s now at' = ok s') : s'.now = s.now := by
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
    rw [ok.injEq] at h; rw [← h]; simpa using owe_up_now_eq how
  · rw [ok.injEq] at h; rw [← h]

private theorem neighbour_timer_now_eq {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : s'.now = s.now := by
  unfold discovery.Link.neighbour_timer at h
  cases hr : n.entry.reach <;> rw [hr] at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · exact apply6_now_eq h
    · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · exact apply6_now_eq h
    · rw [ok.injEq] at h; rw [← h]
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · exact apply6_now_eq h
    · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · exact apply6_now_eq h
    · rw [ok.injEq] at h; rw [← h]

private theorem timers_now_eq {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : s'.now = s.now := by
  have hloop0 : ∀ (st : ArrayLink) (at' : Usize) (res),
      discovery.Link.timers_loop0 Mem st now at' = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) => ∀ st at' res, f st at' = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 =>
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now))
      ?_
    intro f ih st at' res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.now = st.now := by
        split at hst1
        · exact dad_timer_now_eq hst1
        · rw [ok.injEq] at hst1; rw [← hst1]
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 at1 res hres).trans h1
    · rw [ok.injEq] at hres; rw [← hres]
  have hloop1 : ∀ (st : ArrayLink) (pl : Usize) (res),
      discovery.Link.timers_loop1 Mem st now pl = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st pl res, f st pl = ok res → res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now))
      ?_
    intro f ih st pl res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : st1.now = st.now := by
        split at hst1
        · obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨⟨_, _⟩, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_now_eq hst1
            · rw [ok.injEq] at hst1; rw [← hst1]
        · rw [ok.injEq] at hst1; rw [← hst1]
      obtain ⟨pl1, -, hres⟩ := bind_ok_elim hres
      exact (ih st1 pl1 res hres).trans h1
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.timers at h
  obtain ⟨res0, hl0, h⟩ := bind_ok_elim h
  have hn0 := hloop0 s 0#usize res0 hl0
  rcases res0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, now0, _, _, _⟩
  obtain ⟨res1, hl1, h⟩ := bind_ok_elim h
  have hn1 := hloop1 _ 0#usize res1 hl1
  rcases res1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, now1, _, _, _⟩
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact hn1.trans hn0

private theorem resolve6_now_now_eq {s s' : ArrayLink} {now : U64} {addr : U128}
    (h : discovery.Link.resolve6_now Mem s now addr = ok s') : s'.now = s.now := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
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
      · obtain ⟨s1, hne, h⟩ := bind_ok_elim h
        have h1 : s1.now = s.now := note_ns_evicted_now_eq hne
        obtain ⟨⟨_, as_mut_back⟩, -, h⟩ := bind_ok_elim h
        obtain ⟨s2, -, h⟩ := bind_ok_elim h
        generalize as_mut_back s2 = t at h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq] at h; rw [← h]; exact h1
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact h1
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
            have h2 := apply6_now_eq h
            change s'.now = s1.now at h2
            exact h2.trans h1
      · rw [ok.injEq] at h; rw [← h]
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq] at h; rw [← h]
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
            exact apply6_now_eq h

private theorem drop_oldest_unresolved_now_eq {s s' : ArrayLink}
    (h : discovery.Link.drop_oldest_unresolved Mem s = ok s') : s'.now = s.now := by
  have hloop : ∀ m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size k res,
      discovery.Link.drop_oldest_unresolved_loop Mem m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size k = ok res →
      res.now = i6 := by
    intro m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size
    delta discovery.Link.drop_oldest_unresolved_loop
    refine Lean.Order.fix_induct _
      (motive := fun (f : Usize → Result ArrayLink) => ∀ k res, f k = ok res → res.now = i6)
      (Lean.Order.admissible_pi_apply _ fun _ => result_admissible_ok (fun res : ArrayLink => res.now = i6))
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
        rw [ok.injEq] at hres; rw [← hres]; exact pop_owed_now_eq hpop
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.drop_oldest_unresolved at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  exact hloop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem prune_owed_now_eq {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : s'.now = s.now := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res),
      discovery.Link.prune_owed_loop Mem st now size k = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now := by
    intro size
    delta discovery.Link.prune_owed_loop
    unfold discovery.Link.prune_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now)
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.now))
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
        obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
        split at hres
        · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
          exact (ih st1 k res hres).trans (pop_owed_now_eq hpop)
        · split at hres
          · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            exact ih st k1 res hres
          · obtain ⟨o, -, hres⟩ := bind_ok_elim hres
            cases o with
            | none =>
              dsimp only at hres
              obtain ⟨_, -, hres⟩ := bind_ok_elim hres
              obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
              have h1 : st1.now = st.now := by
                split at hst1
                · exact resolve6_now_now_eq hst1
                · rw [ok.injEq] at hst1; rw [← hst1]
              obtain ⟨_, -, hres⟩ := bind_ok_elim hres
              split at hres
              · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
                exact (ih st1 k1 res hres).trans h1
              · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
                obtain ⟨_, -, hres⟩ := bind_ok_elim hres
                obtain ⟨_, -, hres⟩ := bind_ok_elim hres
                split at hres
                · obtain ⟨st2, hdrop, hres⟩ := bind_ok_elim hres
                  exact (ih st2 k res hres).trans ((drop_oldest_unresolved_now_eq hdrop).trans h1)
                · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
                  exact (ih _ k1 res hres).trans h1
            | some _ =>
              dsimp only at hres
              obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
              obtain ⟨_, -, hres⟩ := bind_ok_elim hres
              obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
              have h' := ih _ k1 res hres
              exact h'
    · rw [ok.injEq] at hres; rw [← hres]
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now := by
    split at hs1
    · exact timers_now_eq hs1
    · rw [ok.injEq] at hs1; rw [← hs1]
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s1 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact hn.trans h1

private theorem request_header_now_eq {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.request_header Mem s = ok (o, s')) : s'.now = s.now := by
  unfold Link.request_header at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem prepare_now_ge {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : now.val ≤ s.now.val := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  have hnow1 : now.val ≤ s1.now.val := by
    rw [advance_spec, ok.injEq] at hadv; rw [← hadv]
    by_cases hgt : now > s₀.now
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have : ¬ (s₀.now.val < now.val) := fun h => hgt h
      omega
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.now = s1.now := by
    split at hs2
    · exact timers_now_eq hs2
    · rw [ok.injEq] at hs2; rw [← hs2]
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have h3 : s3.now = s2.now := by
    split at hs3
    · exact prune_owed_now_eq hs3
    · rw [ok.injEq] at hs3; rw [← hs3]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  have h4 : s.now = s3.now := by
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · split at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          · exact request_header_now_eq h
      · split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · exact request_header_now_eq h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  rw [h4, h3, h2]; exact hnow1

/-- `MeetsRfc.header` for `ArrayLink` (both IPv4 and IPv6, `Now`, `Later`, and `Never`). -/
theorem link_header_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h) :
    ∃ o, linkLayer.header s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ 1514 ∧ hd.least.val ≤ 1514 ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ 1514 ∧
            TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
          ∃ es, TopRel c s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ linkLayer.header s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        TopRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  -- Shared `Now` device-refused subgoal (identical for V4 and V6!)
  have hnow_devref : ∀ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
      ∃ es, TopRel c s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    intro hd now f
    obtain ⟨hst, hbe, hae, hue, hde, hte, -⟩ := header_now_device_refused_spec inv rq f
    let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
      runs_single hst
    have hkept' := kept_extend hrun hrun_es hkept
      (xs := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)])
      (by simp [Machines.Calls.tookBelow, ev, hbe, linkReading])
      (by simp [Machines.Calls.tookAbove, ev, hae, linkReading])
      (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, hue, linkReading])
      (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, hde, linkReading])
    have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
      rw [clock_eq_max hrun inv now]
      exact deps.onTime_of_stateInv hrun hrun_es inv inv (le_max_left _ _)
        (by rw [inv.clock_eq]; exact le_max_left _ _) id
    exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hex, hfresh⟩,
      at_of_time_eq (by simp [ev, hte]), hon⟩
  cases hhop : rq.next_hop with
  | V4 a =>
    obtain ⟨o, ho, hnow, hlater, hnever⟩ := header_v4_spec inv rq a hhop
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hwrap⟩ := hnow _ rfl
      have hle_mtu := header_v4_now_le_mtu inv rq a hhop ho
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, hnow_devref _⟩
      intro now out hout_ge hout_eq
      obtain ⟨out', q_step, hwr, hlen', hdrop, hstep, hq_eq⟩ := hwrap now out hout_ge hout_eq
      rw [hq_eq] at hstep
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ 1514 := by
        rw [Machines.Calls.pad_length, h60]
        change max 60 out'.length ≤ 1514
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      let ev := _root_.Link.Calls.Ev.station (.send
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
          (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
        rw [pad_map_ofWire, h60]; change _ = _ ++ List.replicate (60 - out.length) 0
        have : out'.val.length = out.length := hlen'
        rw [this]
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop, h14])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps, linkReading, hpad_eq])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact deps.onTime_of_stateInv hrun hrun_es inv inv (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨s, out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
        ⟨q, runs_append hrun hrun_es, hkept', inv, hex, hfresh⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps]), hon⟩
    · intro hlat now s' hwant hguard
      subst hlat
      obtain ⟨hcond, hne_max, hne_14, hnot⟩ := hlater rfl
      let now1 : U64 := if now > s.now then now else s.now
      let s1 : ArrayLink := { s with now := now1 }
      have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
      have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
      have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
        have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
      have hres4 : fictionet_layer_link.Link.resolve4 Mem s1 s1.now (core.num.U32.from_be_bytes a) = ok s' := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
        rw [inv.medium] at hwant
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, hhop, lift] at hwant
        have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
          have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
        change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1 (core.num.U32.from_be_bytes a)) = ok s' at hwant
        simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
        exact hwant
      have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
      have hex1 : TopExtra s1 (q.at now1.val) := topExtra_tick hex now1 hle
      -- Check if `s1` still satisfies `hcond1`:
      by_cases hcond1 : s1.addresses_len.val > 0 ∨
          ∃ u : U64, s1.unheld_since = .At u ∧ s1.now.val < u.val + s1.keep_ms.val
      · have hnot1 : ∀ n ∈ s1.neighbours.val, n.address = core.num.U32.from_be_bytes a →
            ¬ (n.kept = .Resolved ∧ s1.now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_ok, hres4', hs'_f, inv', -⟩ := resolve4_spec inv1 (core.num.U32.from_be_bytes a)
        rw [hres4, ok.injEq] at hres4'; subst hres4'
        have hex' : TopExtra s' (q.at now1.val) := by rw [hs'_f]; exact hex1
        obtain ⟨harp_lt, hpost⟩ := resolve4_busy_post inv1 (core.num.U32.from_be_bytes a)
          hcond1 hne_max hne_14 hnot1 hres4
        -- Helper: `arp_due < U64.max` immediately gives `wake ≠ U64.max`!
        have hwake_of_arp : ∀ (st : ArrayLink), st.owed_start.val < 8 → st.owed_len.val ≤ 8 →
            st.arp_due.val < U64.max → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st hst hln hlt
          obtain ⟨off, w, -, hw, -, hw_eq, -⟩ := deps.wake_eval st hst hln
          refine ⟨w, hw, ?_⟩
          rw [hw_eq]
          split
          · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
          · split <;> rename_i hc
            · omega
            · have : st.due.val ≤ st.arp_due.val := by
                have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h
                omega
              omega
        refine ⟨Or.inl (hwake_of_arp s' inv'.owed_start_lt inv'.owed_len_le harp_lt), ?_⟩
        intro s'' hprep
        have hs'_now : s'.now = now1 := by rw [hs'_f]
        have hnow_le_s' : now.val ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
        rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
        rw [advance_spec, Std.bind_ok] at hprep
        have hnot_gt : ¬ (s'.now > s'.now) := by
          intro h
          have hlt : s'.now.val < s'.now.val := h
          omega
        simp only [hnot_gt, ↓reduceIte] at hprep
        -- Step through `timers` and `prune_owed` preserving all ARP fields!
        obtain ⟨s2, q2, htm, inv2, hex2, h2_arp⟩ : ∃ s2 q2,
            (if s'.now >= s'.due then discovery.Link.timers Mem s' s'.now else ok s') = ok s2 ∧
            StateInv c s2 q2 ∧ TopExtra s2 q2 ∧
            (s2.now = s'.now ∧ s2.addresses_len = s'.addresses_len ∧
             s2.neighbours = s'.neighbours ∧ s2.unheld_since = s'.unheld_since ∧
             s2.keep_ms = s'.keep_ms ∧ s2.arp_due = s'.arp_due) := by
          by_cases hge : s'.now >= s'.due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
            obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, hex2, -, h1, h2, h3, h4, h5, h6, -, -⟩ :=
              deps.timers_spec inv' hex'
            exact ⟨s2, q2, htm, inv2, hex2, h1, h2, h3, h4, h5, h6⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
            exact ⟨s', q.at now1.val, rfl, inv', hex', rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [htm, Std.bind_ok] at hprep
        obtain ⟨s3, q3, hpr, inv3, h3_arp⟩ : ∃ s3 q3,
            (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s'.now else ok s2) = ok s3 ∧
            StateInv c s3 q3 ∧
            (s3.now = s'.now ∧ s3.addresses_len = s'.addresses_len ∧
             s3.neighbours = s'.neighbours ∧ s3.unheld_since = s'.unheld_since ∧
             s3.keep_ms = s'.keep_ms ∧ s3.arp_due = s'.arp_due) := by
          by_cases hpos_o : s2.owed_len > 0#usize
          · have h2n : s'.now = s2.now := h2_arp.1.symm
            rw [ite_eq_left_of_eq_true _ _ (eq_true hpos_o), h2n]
            obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, -, h1, h2, h3, h4, h5, h6, -, -, -⟩ :=
              deps.prune_owed_spec inv2 hex2
            exact ⟨s3, q3, hpr, inv3, h1, h2.trans h2_arp.2.1,
              h3.trans h2_arp.2.2.1, h4.trans h2_arp.2.2.2.1,
              h5.trans h2_arp.2.2.2.2.1, h6.trans h2_arp.2.2.2.2.2⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos_o)]
            exact ⟨s2, q2, rfl, inv2, h2_arp⟩
        rw [hpr, Std.bind_ok] at hprep
        obtain ⟨ready, hready, -, -, -⟩ := deps.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
        rw [hready, Std.bind_ok] at hprep
        have hreq_or_lt : (if s'.now < s3.arp_due then ok (none, s3)
            else fictionet_layer_link.Link.request_header Mem s3) = ok (none, s'') := by
          by_cases hreq_eq : ready = s3.owed_len
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep
            by_cases hgd : s'.now >= s3.due
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)] at hprep
              obtain ⟨len, -, -, -, -, -, -, -, -, hrl, -, -⟩ :=
                deps.nd_ready_len_spec s3 s'.now inv3.own_len_le
              rw [hrl, Std.bind_ok] at hprep
              by_cases hlpos : len > 0#usize
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hlpos), ok.injEq, Prod.mk.injEq] at hprep
                cases hprep.1
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hlpos)] at hprep; exact hprep
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)] at hprep; exact hprep
          · exfalso
            rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), array_as_ref_eq, Std.bind_ok] at hprep
            have hlt_r : ready.val < s3.owed_len.val := by
              obtain ⟨r', hr', hr'_le, -, -⟩ := deps.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
              rw [hready, ok.injEq] at hr'; subst hr'
              have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
            have h8 : s3.owed.to_slice.len = 8#usize :=
              UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
            obtain ⟨idx, hidx, hidx_lt⟩ : ∃ idx : Usize, ring_at s3.owed_start ready s3.owed.to_slice.len = ok idx ∧ idx.val < 8 := by
              unfold ring_at
              have hlen_le := inv3.owed_len_le; have hst_lt := inv3.owed_start_lt
              have h8v : (8#usize).val = 8 := rfl
              rw [h8]
              have hadd_le : s3.owed_start.val + ready.val ≤ Usize.max := by
                clear * - hlen_le hst_lt hlt_r; scalar_tac
              obtain ⟨s_add, hs_add, hs_addv⟩ := LinkStationSend.ok_of_spec
                (Usize.add_spec (x := s3.owed_start) (y := ready) hadd_le)
              rw [hs_add, Std.bind_ok]
              by_cases hc : s_add >= 8#usize
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
                have hge8 : 8 ≤ s_add.val := hc
                obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s_add) (y := 8#usize) (by omega))
                exact ⟨d, hd, by omega⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                have hlt8 : s_add.val < 8 := by
                  have : ¬ (8 ≤ s_add.val) := fun h => hc h
                  omega
                exact ⟨s_add, rfl, hlt8⟩
            rw [hidx, Std.bind_ok] at hprep
            obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
              (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
            rw [hitem, Std.bind_ok] at hprep
            obtain ⟨n, hn, -, -, -, -⟩ := deps.owed_len_of_spec item
            rw [hn, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
            cases hprep.1
        by_cases hlt_a : s'.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_a), ok.injEq, Prod.mk.injEq] at hreq_or_lt
          obtain ⟨-, rfl⟩ := hreq_or_lt
          exact hwake_of_arp s3 inv3.owed_start_lt inv3.owed_len_le (by rw [h3_arp.2.2.2.2.2]; exact harp_lt)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_a)] at hreq_or_lt
          have hge_a : s'.arp_due.val ≤ s'.now.val := by
            have : ¬ (s'.now.val < s3.arp_due.val) := fun h => hlt_a h
            rw [h3_arp.2.2.2.2.2] at this; omega
          have hcond3 :
              (s3.addresses_len.val = 0 ∧ ∃ u : U64, s3.unheld_since = .At u ∧ s3.now.val < u.val + s3.keep_ms.val) ∨
              (s3.addresses_len.val > 0 ∧
                ((∃ n ∈ s3.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
                  (s3.now.val ≥ U64.max - 1 ∧
                    fictionet_layer_link.Link.free_place Mem s3 s3.now = ok 8#usize))) := by
            rcases hpost with ⟨h0, u, hu, hlv⟩ | ⟨hpos, hunres | ⟨hfp8, hlt_m1⟩⟩
            · left; exact ⟨by rw [h3_arp.2.1]; exact h0, u, by rw [h3_arp.2.2.2.1]; exact hu,
                by rw [h3_arp.1, h3_arp.2.2.2.2.1]; exact hlv⟩
            · right; refine ⟨by rw [h3_arp.2.1]; exact hpos, Or.inl ?_⟩
              rw [h3_arp.2.2.1]; exact hunres
            · right; refine ⟨by rw [h3_arp.2.1]; exact hpos, Or.inr ⟨?_, ?_⟩⟩
              · rw [h3_arp.1]; by_contra hlt_n; exact absurd (hlt_m1 (by omega)) (by omega)
              · rw [free_place_congr s3 s' h3_arp.2.2.1 h3_arp.1]; exact hfp8
          have hs''_arp := request_header_busy_of_resolve4 inv3
            (by rw [h3_arp.2.2.2.2.2]; exact harp_lt) hreq_or_lt hcond3
          obtain ⟨_, s3', hreq', hs3'_f, inv3', -, -⟩ := request_header_spec inv3
          rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at hreq'; obtain ⟨-, rfl⟩ := hreq'
          exact hwake_of_arp s'' inv3'.owed_start_lt inv3'.owed_len_le hs''_arp
      · -- `¬ hcond1`: contradicted by `hguard` (either `prepare s₀ now = ok (none, s)` or `header s' rq = ok .Later`)!
        exfalso
        rcases hguard with ⟨s₀, hprep₀⟩ | hhd'
        · have hnow_le : now.val ≤ s.now.val := prepare_now_ge hprep₀
          have hnow1_eq : s1.now = s.now :=
            UScalar.eq_of_val_eq (by change now1.val = s.now.val; rw [hnow1_val]; omega)
          apply hcond1
          rcases hcond with hpos | ⟨u, hu, hlive⟩
          · exact Or.inl hpos
          · exact Or.inr ⟨u, hu, by rw [hnow1_eq]; exact hlive⟩
        · obtain ⟨s'_ok, hres4', hs'_f, inv', -⟩ := resolve4_spec inv1 (core.num.U32.from_be_bytes a)
          rw [hres4, ok.injEq] at hres4'; subst hres4'
          obtain ⟨o', ho', -, hlater', -⟩ := header_v4_spec inv' rq a hhop
          change linkLayer.header s' rq = ok o' at ho'
          rw [hhd', ok.injEq] at ho'; subst ho'
          obtain ⟨hcond', -, -, -⟩ := hlater' rfl
          rw [hs'_f] at hcond'
          exact hcond1 hcond'
    · intro f heq now
      subst heq
      -- Prove directly on `q` without timed flushes using `hfresh`!
      have heth := LinkStationSend.header_eth Mem s rq a inv.medium hhop
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = _ at ho
      rw [heth] at ho
      have hstep : _root_.Link.Calls.Step c q
          (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) q := by
        by_cases hbig : rq.bytes > MTU
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbig), ok.injEq] at ho
          cases ho
          have hgt : rq.bytes.val > 1500 := by
            have hmtu : MTU.val = 1500 := by simp [MTU]
            scalar_tac
          exact ⟨Or.inl ⟨rfl, Or.inl ⟨by simp [a.property], hgt⟩⟩, rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbig)] at ho
          cases er : Link.destination Mem s (.V4 a) with
          | vis _ _ => simp [er] at ho
          | div => simp [er] at ho
          | ret dst =>
            simp only [er, bind_tc_ok, Std.bind_ok] at ho
            cases dst with
            | some _ => simp [core.option.Option.is_some] at ho
            | none =>
              simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                unheld_live_spec, Std.bind_ok] at ho
              have ⟨hf_eq, h0, hnot_live⟩ : f = .LocalNetwork ∧ s.addresses_len = 0#usize ∧
                  (∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val) := by
                cases hu : s.unheld_since with
                | Never =>
                  simp only [hu, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at ho
                  split at ho
                  · rename_i hc; rw [ok.injEq] at ho; cases ho
                    simp only [decide_eq_true_eq] at hc
                    exact ⟨rfl, hc, fun u hu' => by cases hu'⟩
                  · rw [ok.injEq] at ho; cases ho
                | At u0 =>
                  simp only [hu] at ho
                  split at ho
                  · rename_i hc; rw [ok.injEq] at ho; cases ho
                    simp only [Bool.and_eq_true, decide_eq_true_eq, not_lt] at hc
                    exact ⟨rfl, hc.1, fun u hu' => by cases hu'; exact hc.2⟩
                  · rw [ok.injEq] at ho; cases ho
              subst hf_eq
              obtain ⟨hne_bc, hne_mc, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup er
              have hbytes_a : bytes4 (core.num.U32.from_be_bytes a) = a.val.map _root_.Link.ofWire :=
                bytes4_from_be_bytes a
              have haddrs_nil : q.addrs4 = [] := by simp [inv.addrs4_eq, h0]
              have hno_tbl : ¬ ∃ ea ∈ q.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
                  ea.1.spa = a.val.map _root_.Link.ofWire := by
                rintro ⟨ea, hea, -, hspa⟩
                have hlt_ea : s.now.val < ea.2 + s.keep_ms.val := by
                  have := hfresh ea hea; rw [inv.clock_eq, inv.station_timeout] at this; exact this
                rcases inv.table_in_nb ea hea hlt_ea with ⟨m, hm, hmr, hmea, -, hmu⟩ | ⟨u, hu, hle_u⟩
                · have hm_addr : m.address = core.num.U32.from_be_bytes a := by
                    apply bytes4_inj; rw [hbytes_a, ← hspa, hmea]
                  exact hnot_held m hm hm_addr ⟨hmr, by rw [hmu]; exact hlt_ea⟩
                · have := hnot_live u hu; omega
              exact ⟨Or.inr (Or.inl ⟨rfl, by simp [a.property], hne_bc, hne_mc, hno_tbl, haddrs_nil⟩), rfl⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact deps.onTime_of_stateInv hrun hrun_es inv inv (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hex, hfresh⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon⟩
  | V6 a =>
    obtain ⟨o, ho, hnow, hlater, hnever⟩ := deps.header_v6_spec inv rq a hhop
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hle_mtu, -, -⟩ := hnow _ rfl
      have hmtu_le : s.nd.link_mtu.val ≤ 1500 := inv.mtu_bounds.2
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, hnow_devref _⟩
      intro now out hout_ge hout_eq
      obtain ⟨s1, out', r, q1, hwr, hlen', hdrop, hstep, inv1, hex1, hcl1⟩ :=
        deps.wrap_v6_eth_spec inv rq a hhop _ ho now out hout_ge hout_eq
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ 1514 := by
        rw [Machines.Calls.pad_length, h60]
        change max 60 out'.length ≤ 1514
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      let ev := _root_.Link.Calls.Ev.send6 (max s.now.val now.val)
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        (ip6Of (core.num.U128.from_be_bytes a)) r
        ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q1 :=
        runs_single hstep
      obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
        finish_topRel deps hrun hkept inv hrun_es (now := now)
          (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                  .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
          (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop, h14])
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, h60])
          (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          inv1 (hex1 hex) (step_clock hstep).2 hcl1
      exact ⟨s1, out', es_all, hwr, hlen', by rw [h14]; exact hdrop, hpad_len, hrel', hat, hon⟩
    · intro hlat now s' hwant hguard
      subst hlat
      obtain ⟨-, hcond6⟩ := hlater rfl
      let now1 : U64 := if now > s.now then now else s.now
      let s1 : ArrayLink := { s with now := now1 }
      have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
      have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
      have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
        have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
      have hres6 : discovery.Link.resolve6 Mem s1 s1.now (core.num.U128.from_be_bytes a) = ok s' := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
        rw [inv.medium] at hwant
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, hhop, lift] at hwant
        have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
          have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
        change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 } now1 (core.num.U128.from_be_bytes a)) = ok s' at hwant
        simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
        exact hwant
      have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
      have hex1 : TopExtra s1 (q.at now1.val) := topExtra_tick hex now1 hle
      obtain ⟨s2, -, -, hres6', -, -, -, -, -, -, -, -, -, hs2_now, hbusy6⟩ :=
        deps.resolve6_spec inv1 hex1 (core.num.U128.from_be_bytes a)
      rw [hres6, ok.injEq] at hres6'; subst hres6'
      have hcond6_1 :
          (Link.stale_would_fill_active Mem s1 (.V6 a) = ok true ∧ activeCount s1.nd.cache.val = 7) ∨
          (Link.destination Mem s1 (.V6 a) = ok none ∧
            let addr := core.num.U128.from_be_bytes a
            addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
            (∃ src, nd.Nd.assigned_source Mem s1.nd = ok src ∧
              (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s1.nd = ok true))) := hcond6
      obtain ⟨hbusy_s', hprep_s'⟩ := hbusy6 a rfl hcond6_1
      have hnow_le_s' : now.val ≤ s'.now.val := by rw [hs2_now, hnow1_val]; exact le_max_right _ _
      have hprep_eq := prepare_eq_at_now s' now hnow_le_s'
      refine ⟨?_, fun s'' hp => hprep_s' s'' (by rwa [← hprep_eq])⟩
      rcases hbusy_s' with hw | ⟨hd, s'', hp⟩
      · exact Or.inl hw
      · exact Or.inr ⟨hd, s'', by rwa [hprep_eq]⟩
    · intro f heq now
      subst heq
      have hstep := hnever f rfl
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact deps.onTime_of_stateInv hrun hrun_es inv inv (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hex, hfresh⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon⟩

/-- `MeetsRfc.prepare` for `ArrayLink` (including `emit`, `unsent`, `OnTime (t+1) t`, and quiescence `Finished`). -/
theorem link_prepare_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ 1514 ∧ hd.len.val ≤ 1514 ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        ∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, hrun, hkept, inv, hex, hfresh⟩ := hrel
  have hclk := clock_eq_max hrun inv now
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hex1 : TopExtra s1 q1 := topExtra_with_missedDeadline (topExtra_tick hex now1 hle) m_tick
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  -- Step 2: optional `timers`
  obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hclean2, hs2_now⟩ :
      ∃ s2 es2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 ∧
        es2.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s2 q2 ∧ TopExtra s2 q2 ∧
        (CleanAt c s1 q1 now1.val → CleanAt c s2 q2 now1.val) ∧
        s2.now = now1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2, hs2n, -⟩ :=
        deps.timers_spec inv1 hex1
      exact ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hex2, hcl2, hs2n⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hex1, id, rfl⟩
  -- Step 3: optional `prune_owed`
  obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hex3, hclean3, hs3_now, hpruned3⟩ :
      ∃ s3 es3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        Machines.Rfc.Runs (fun x => x = q2) (_root_.Link.Calls.Step c) es3 q3 ∧
        es3.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es3, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s3 q3 ∧ TopExtra s3 q3 ∧
        (CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val) ∧
        s3.now = now1 ∧
        (∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          (∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val ≤ t0.val + 1000) ∧
          (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∃ en, q3.nd.cache (ip6Of out.destination) = some en ∧
              en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
          (out.target_link = .Resolve →
            ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) := by
    by_cases hpos_o : s2.owed_len > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos_o)]
      have hs2_n : s1.now = s2.now := hs2_now.symm
      rw [hs2_n]
      obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hex3, hcl3,
        hs3n, -, -, -, -, -, -, -, hpr_post⟩ := deps.prune_owed_spec inv2 hex2
      exact ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, by simpa [hs2_now] using ht3,
        inv3, hex3, by simpa [hs2_now] using hcl3, hs3n.trans hs2_now, hpr_post⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos_o)]
      have hlen0 : s2.owed_len.val = 0 := by
        have : ¬ (0 < s2.owed_len.val) := fun h => hpos_o (by scalar_tac)
        omega
      refine ⟨s2, [], q2, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv2, hex2, id, hs2_now, ?_⟩
      intro out hm; rw [hlen0, ringElems_zero] at hm; cases hm
  -- Combine Steps 1..3
  let es13 := .tick now1.val :: (es2 ++ es3)
  have hrun13 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es13 q3 :=
    runs_append hrun1 (runs_append hrun2 hrun3)
  have hb13 : es13.flatMap (_root_.Link.Calls.rfc c).below = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hb2, hb3, List.append_nil]; rfl
  have ha13 : es13.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, ha2, ha3, List.append_nil]; rfl
  have hu13 : es13.flatMap (_root_.Link.Calls.rfc c).up = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hu2, hu3, List.append_nil]; rfl
  have hd13 : es13.flatMap (_root_.Link.Calls.rfc c).down = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hd2, hd3, List.append_nil]; rfl
  have ht13 : ∀ e ∈ es13, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val) := by
    intro e he
    simp only [es13, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h2 | h3
    · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
    · simpa [hnow1_val] using ht2 e h2
    · simpa [hnow1_val] using ht3 e h3
  have hclean13 : CleanAt c s q (max s.now.val now.val) → CleanAt c s3 q3 (max s.now.val now.val) :=
    fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl))
  have hclk3 : q3.arp.clock = max s.now.val now.val := by rw [inv3.clock_eq, hs3_now, hnow1_val]
  -- Shared `unsent` helper for any `(s', es_all)` satisfying `TopRel c s' (l ++ es_all) h`
  have hunsent_of : ∀ {s' : ArrayLink} {es_all : List _root_.Link.Calls.Ev}
      (hd : fictionet_core.layer.Header fictionet_interface_frames.Device),
      TopRel c s' (l ++ es_all) h →
      ∀ f : fictionet_interface_datagrams.SendRefusal,
        ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
          TopRel c s'' (l ++ es_all ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
    intro s' es_all hd hrel' f
    obtain ⟨q', hrun', hkept', inv', hex', hfresh'⟩ := hrel'
    obtain ⟨hun, hst, hbe, hae, hue, hde, hte, -⟩ := unsent_spec inv' now f
    let ev := _root_.Link.Calls.Ev.deviceRefusedOwn (readSendRefusal f)
    have hrun_u : Machines.Rfc.Runs (fun x => x = q') (_root_.Link.Calls.Step c) [ev] q' :=
      runs_single hst
    have hkept'' := kept_extend hrun' hrun_u hkept'
      (xs := [.down (.request hd.requested), .unsent f])
      (by simp [Machines.Calls.tookBelow, ev, hbe, linkReading])
      (by simp [Machines.Calls.tookAbove, ev, hae])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev, hue])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev, hde, linkReading])
    have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [ev]
        ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
        ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
      rw [clock_eq_max hrun' inv' now]
      exact deps.onTime_of_stateInv hrun' hrun_u inv' inv' (le_max_left _ _)
        (by rw [inv'.clock_eq]; exact le_max_left _ _) id
    exact ⟨s', [ev], hun, ⟨q', runs_append hrun' hrun_u, hkept'', inv', hex', hfresh'⟩,
      at_of_time_eq (by simp [ev, hte]), hon'⟩
  -- Shared `none` finishing helper
  have hfinish_none : ∀ {s' : ArrayLink} {q' : _root_.Link.Calls.State}
      (inv' : StateInv c s' q') (hex' : TopExtra s' q')
      (hclk' : q'.arp.clock = max s.now.val now.val)
      (hs'_now : s'.now = now1)
      (hs'_owed : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len ∧
        s'.nd = s3.nd)
      (hclean' : CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val))
      (hprep_eq : linkLayer.prepare s now = ok (none, s'))
      (hrun_p : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es13 q'),
      ∃ o s_out es_out, linkLayer.prepare s now = ok (o, s_out) ∧
        TopRel c s_out (l ++ es_out) h ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_out ∧
        (∀ hd, o = some hd → hd.len.val ≤ 1514 ∧ hd.len.val ≤ 1514 ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', linkLayer.emit s_out now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
              TopRel c s'' (l ++ es_out ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)) ∧
          ∀ f : fictionet_interface_datagrams.SendRefusal,
            ∃ s'' es', linkLayer.unsent s_out now f = ok s'' ∧
              TopRel c s'' (l ++ es_out ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)) ∧
        (o = none →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
          ((∃ s'', linkTakes.pull s_out now = ok (.Nothing, s'')) →
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
              ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
            ∀ w : U64, linkLayer.wake s_out = ok w → w.val = U64.max →
              (_root_.Link.Calls.rfc c).Recoverable (l ++ es_out) ((_root_.Link.Calls.rfc c).latest (l ++ es_out)) →
              (_root_.Link.Calls.rfc c).Finished (l ++ es_out))) := by
    intro s' q' inv' hex' hclk' hs'_now hs'_owed hclean' hprep_eq hrun_p
    obtain ⟨es_all, qf, hrun_all, hrel', hat, hon, invf, hexf, hfreshf, hclean_all⟩ :=
      finish_topRel deps hrun hkept inv hrun_p (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13)
        (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, hu13])
        (by simp [Machines.Calls.downs, hd13])
        ht13 inv' hex' hclk' hclean'
    refine ⟨none, s', es_all, hprep_eq, by simpa using hrel', hat, (fun _ hc => by cases hc),
      fun _ => ⟨hon, fun hpull_nothing => ⟨?_, ?_⟩⟩⟩
    · rw [hclk]
      apply deps.onTime_of_stateInv hrun hrun_all inv invf (le_max_left _ _)
        (by rw [invf.clock_eq, hs'_now, hnow1_val]; omega)
      intro hcl
      have hcl_now := hclean_all hcl
      rw [← hnow1_val, ← hs'_now] at hcl_now ⊢
      exact deps.prepare_none_not_overdue now inv hex invf hprep_eq hpull_nothing hcl_now
    · intro w hw hw_max hrec
      apply deps.quiescent_finished_of_pruned invf (runs_append hrun hrun_all) hw hw_max _ hfreshf hrec
      intro out hm hres
      rw [hs'_owed.1, hs'_owed.2.1, hs'_owed.2.2.1] at hm
      rw [hs'_owed.2.2.2]
      exact (hpruned3 out hm).2.2 hres
  -- Step 4: `ready_owed_offset`
  obtain ⟨ready, hready, hready_le, hready_prev, hready_at⟩ :=
    deps.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hprep_prefix : linkLayer.prepare s now =
      (if ready = s3.owed_len then
        if s1.now >= s3.due then do
          let len ← discovery.Link.nd_ready_len Mem s3 s1.now
          if len > 0#usize then ok (some { len, requested := (), least := 0#usize }, s3)
          else if s1.now < s3.arp_due then ok (none, s3)
          else fictionet_layer_link.Link.request_header Mem s3
        else if s1.now < s3.arp_due then ok (none, s3)
        else fictionet_layer_link.Link.request_header Mem s3
      else do
        let s_ow ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed
        let i := Slice.len s_ow
        let idx ← ring_at s3.owed_start ready i
        let o ← Slice.index_usize s_ow idx
        let i1 ← fictionet_layer_link.Link.owed_len_of Mem o
        ok (some { len := i1, requested := (), least := 0#usize }, s3)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [advance_spec, Std.bind_ok]
    dsimp only [s1] at htm hpr ⊢
    rw [htm, Std.bind_ok, hpr, Std.bind_ok, hready, Std.bind_ok]
  -- Helper for `advance s3 now = ok s3`
  have hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (now > s3.now) := by
      intro h
      have hlt : s3.now.val < now.val := h
      rw [hs3_now] at hlt; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : ready = s3.owed_len
  · -- Branch A: no owed frame ready; check `nd_ready_len` then `request_header`
    rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep_prefix
    by_cases hge_due : s1.now >= s3.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge_due)] at hprep_prefix
      obtain ⟨len, -, -, -, -, -, -, -, -, hlen_ok, hlen_le86, -⟩ :=
        deps.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hlen_ok, Std.bind_ok] at hprep_prefix
      by_cases hlen_pos : len > 0#usize
      · -- Branch A1: ND ready frame (`dadNs` / `ns` / `rs`)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)] at hprep_prefix
        let hd_nd : fictionet_core.layer.Header fictionet_interface_frames.Device :=
          { len, requested := (), least := 0#usize }
        obtain ⟨es_all, qf, -, hrel', hat, hon, invf, hexf, hfreshf, -⟩ :=
          finish_topRel deps hrun hkept inv hrun13 (xs := [])
            (by simpa [Machines.Calls.tookBelow] using hb13)
            (by simpa [Machines.Calls.tookAbove] using ha13)
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
            (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
            ht13 inv3 hex3 hclk3 hclean13
        have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
        refine ⟨some hd_nd, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
        intro hd' hhd; cases hhd
        refine ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, hon, ?_, hunsent_of hd_nd hrel_h⟩
        intro out hout_len
        obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel_h
        have hpos_v : 0 < len.val := hlen_pos
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by
          rw [hs3_now]; exact hlen_ok
        obtain ⟨s'', out', ev, q'', hwnr, hout'_len, hstep_nd, hbe, hae, hue, hde, hte, inv'', hex'', hcl''⟩ :=
          deps.write_nd_ready_spec inv_r hex_r out len hlen_s3 hpos_v hout_len
        have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
            hwnr, Std.bind_ok]
          simp
        have hmax_s3 : max s3.now.val now.val = s3.now.val :=
          Nat.max_eq_left (by rw [hs3_now]; exact hnow_le_now1)
        have hrun_ev : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [ev] q'' :=
          runs_single hstep_nd
        obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
          finish_topRel deps hrun_r hkept_r inv_r hrun_ev
            (xs := [.down (.unit () out'.val)])
            (by simp [Machines.Calls.tookBelow, hbe])
            (by simp [Machines.Calls.tookAbove, hae])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hue])
            (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hde, linkReading])
            (by intro e he; simp at he; subst he; exact Or.inr (by rw [hte, hmax_s3]))
            inv'' hex''
            (by have := (step_clock hstep_nd); rw [hte] at this; rw [this.2, hmax_s3])
            (by rw [hmax_s3]; exact hcl'')
        exact ⟨s'', out', es_em, hemit, hout'_len, hrel'', hat', hon'⟩
      · -- Branch A2: `len = 0`, check `arp_due` / `request_header`
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlen_pos)] at hprep_prefix
        by_cases hlt_arp : s1.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
          exact hfinish_none inv3 hex3 hclk3 hs3_now ⟨rfl, rfl, rfl, rfl⟩ hclean13 hprep_prefix hrun13
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
          obtain ⟨o_r, s4, hreq, hs4_f, inv4, hsome_r, -⟩ := request_header_spec inv3
          rw [hreq] at hprep_prefix
          cases o_r with
          | none =>
            have hex4 : TopExtra s4 q3 := by rw [hs4_f]; exact hex3
            exact hfinish_none inv4 hex4 hclk3 (by rw [hs4_f]; exact hs3_now)
              (by rw [hs4_f]; exact ⟨rfl, rfl, rfl, rfl⟩)
              (fun hcl => by rw [hs4_f]; exact hclean13 hcl) hprep_prefix hrun13
          | some hd_r =>
            obtain ⟨rfl, hs4_eq, idx, hwanted, hidx_lt⟩ := hsome_r _ rfl
            rw [hs4_eq] at hprep_prefix
            have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
            obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
              finish_topRel deps hrun hkept inv hrun13 (xs := [])
                (by simpa [Machines.Calls.tookBelow] using hb13)
                (by simpa [Machines.Calls.tookAbove] using ha13)
                (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
                (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
                ht13 inv3 hex3 hclk3 hclean13
            have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
            refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
            intro hd' hhd; cases hhd
            refine ⟨by dsimp only; rw [h60]; omega, by dsimp only; rw [h60]; omega, hon, ?_, hunsent_of _ hrel_h⟩
            intro out hout_len
            obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel_h
            obtain ⟨s'', out', es_w, q'', hwr, hout'_len, hrun_w, hbw, haw, huw, hdw, htw, inv'', hex_w, hcl_w⟩ :=
              write_request_preserves_nd inv_r idx hwanted hidx_lt out (by rw [← h60]; exact hout_len)
            -- Show `write_nd_ready s3 s3.now out = ok (false, s3, out)` since `nd_ready_len = 0`!
            have hlen0 : len.val = 0 := by
              have hnot : ¬ (0 < len.val) := fun h => hlen_pos h
              omega
            obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl', -, hiff0, -⟩ :=
              deps.nd_ready_len_spec s3 s3.now inv3.own_len_le
            have hrl_eq : len' = len := by
              rw [hs3_now] at hrl'; rw [hlen_ok, ok.injEq] at hrl'; exact hrl'.symm
            subst hrl_eq
            obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0.mp hlen0
            have hwnr_f : discovery.Link.write_nd_ready Mem s3 s3.now out = ok (false, s3, out) := by
              unfold discovery.Link.write_nd_ready
              rw [hdad, Std.bind_ok]
              have h1 : ¬ (dad < s3.nd.own_len) := by
                intro h; have hlt : dad.val < s3.nd.own_len.val := h
                omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns, Std.bind_ok]
              have h2 : ¬ (ns < 8#usize) := by
                intro h; have hlt : ns.val < 8 := h
                omega
              have hclen : nd.Nd.cache_len Mem s3.nd = ok 8#usize := by
                unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
                congr 1
                exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.nd.cache.property])
              rw [hclen, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2), hrs, Std.bind_ok, hrs_f]
              simp
            have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
              change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
              unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
              rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
                hwnr_f, Std.bind_ok]
              change (if false = true then ok (s3, out) else Link.write_request Mem s3 out) = ok (s'', out')
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hwr
            have hmax_s3 : max s3.now.val now.val = s3.now.val :=
              Nat.max_eq_left (by rw [hs3_now]; exact hnow_le_now1)
            have hclk_q'' : q''.arp.clock = max s3.now.val now.val := by
              rw [hmax_s3, inv''.clock_eq]
              have := runs_clock_eq_latest (runs_append hrun_r hrun_w)
              have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c)
                (at_of_time_eq (fun e he => Or.inr (htw e he)))
              rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun_r, inv_r.clock_eq] at this
              rcases hlat with h1 | rfl
              · rw [inv''.clock_eq] at this; omega
              · simp [Machines.Rfc.latest] at this; rw [inv''.clock_eq] at this; omega
            obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
              finish_topRel deps hrun_r hkept_r inv_r hrun_w
                (xs := [.down (.unit () out'.val)])
                (by simpa [Machines.Calls.tookBelow] using hbw)
                (by simpa [Machines.Calls.tookAbove] using haw)
                (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, huw])
                (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hdw, linkReading])
                (fun e he => Or.inr (by rw [htw e he, hmax_s3]))
                inv'' (hex_w hex_r) hclk_q'' (by rw [hmax_s3]; exact hcl_w)
            exact ⟨s'', out', es_em, hemit, by rw [h60]; exact hout'_len, hrel'', hat', hon'⟩
    · -- Branch A3: `s1.now < s3.due`, check `arp_due` / `request_header`
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge_due)] at hprep_prefix
      by_cases hlt_arp : s1.now < s3.arp_due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
        exact hfinish_none inv3 hex3 hclk3 hs3_now ⟨rfl, rfl, rfl, rfl⟩ hclean13 hprep_prefix hrun13
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
        obtain ⟨o_r, s4, hreq, hs4_f, inv4, hsome_r, -⟩ := request_header_spec inv3
        rw [hreq] at hprep_prefix
        cases o_r with
        | none =>
          have hex4 : TopExtra s4 q3 := by rw [hs4_f]; exact hex3
          exact hfinish_none inv4 hex4 hclk3 (by rw [hs4_f]; exact hs3_now)
            (by rw [hs4_f]; exact ⟨rfl, rfl, rfl, rfl⟩)
            (fun hcl => by rw [hs4_f]; exact hclean13 hcl) hprep_prefix hrun13
        | some hd_r =>
          obtain ⟨rfl, hs4_eq, idx, hwanted, hidx_lt⟩ := hsome_r _ rfl
          rw [hs4_eq] at hprep_prefix
          have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
          obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
            finish_topRel deps hrun hkept inv hrun13 (xs := [])
              (by simpa [Machines.Calls.tookBelow] using hb13)
              (by simpa [Machines.Calls.tookAbove] using ha13)
              (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
              (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
              ht13 inv3 hex3 hclk3 hclean13
          have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
          intro hd' hhd; cases hhd
          refine ⟨by dsimp only; rw [h60]; omega, by dsimp only; rw [h60]; omega, hon, ?_, hunsent_of _ hrel_h⟩
          intro out hout_len
          obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel_h
          obtain ⟨s'', out', es_w, q'', hwr, hout'_len, hrun_w, hbw, haw, huw, hdw, htw, inv'', hex_w, hcl_w⟩ :=
            write_request_preserves_nd inv_r idx hwanted hidx_lt out (by rw [← h60]; exact hout_len)
          -- Show `write_nd_ready s3 s3.now out = ok (false, s3, out)` because `s3.now < s3.due`!
          have hlt_due : s3.now.val < s3.due.val := by
            have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
            dsimp only [s1] at this; rw [hs3_now]; omega
          have hwnr_f : discovery.Link.write_nd_ready Mem s3 s3.now out = ok (false, s3, out) := by
            obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl', -, hiff0, hlt0⟩ :=
              deps.nd_ready_len_spec s3 s3.now inv3.own_len_le
            obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0.mp (hlt0 inv3.due_bound hlt_due)
            unfold discovery.Link.write_nd_ready
            rw [hdad, Std.bind_ok]
            have h1 : ¬ (dad < s3.nd.own_len) := by
              intro h; have hlt : dad.val < s3.nd.own_len.val := h
              omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns, Std.bind_ok]
            have h2 : ¬ (ns < 8#usize) := by
              intro h; have hlt : ns.val < 8 := h
              omega
            have hclen : nd.Nd.cache_len Mem s3.nd = ok 8#usize := by
              unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
              congr 1
              exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.nd.cache.property])
            rw [hclen, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2), hrs, Std.bind_ok, hrs_f]
            simp
          have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
              hwnr_f, Std.bind_ok]
            change (if false = true then ok (s3, out) else Link.write_request Mem s3 out) = ok (s'', out')
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hwr
          have hmax_s3 : max s3.now.val now.val = s3.now.val :=
            Nat.max_eq_left (by rw [hs3_now]; exact hnow_le_now1)
          have hclk_q'' : q''.arp.clock = max s3.now.val now.val := by
            rw [hmax_s3]
            have := runs_clock_eq_latest (runs_append hrun_r hrun_w)
            have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c)
              (at_of_time_eq (fun e he => Or.inr (htw e he)))
            rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun_r, inv_r.clock_eq] at this
            rcases hlat with h1 | rfl
            · omega
            · simp [Machines.Rfc.latest] at this; omega
          obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
            finish_topRel deps hrun_r hkept_r inv_r hrun_w
              (xs := [.down (.unit () out'.val)])
              (by simpa [Machines.Calls.tookBelow] using hbw)
              (by simpa [Machines.Calls.tookAbove] using haw)
              (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, huw])
              (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hdw, linkReading])
              (fun e he => Or.inr (by rw [htw e he, hmax_s3]))
              inv'' (hex_w hex_r) hclk_q'' (by rw [hmax_s3]; exact hcl_w)
          exact ⟨s'', out', es_em, hemit, by rw [h60]; exact hout'_len, hrel'', hat', hon'⟩
  · -- Branch B: `ready < s3.owed_len`, emit queued ARP reply or queued ND NA!
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at hprep_prefix
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have h8 : s3.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
    have hidx_spec : ∃ idx : Usize, ring_at s3.owed_start ready 8#usize = ok idx ∧
        idx.val = (s3.owed_start.val + ready.val) % 8 ∧ idx.val < 8 := by
      unfold ring_at
      have hlen_le := inv3.owed_len_le; have hst_lt := inv3.owed_start_lt
      obtain ⟨sa, hsa, hsav⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := s3.owed_start) (y := ready) (by scalar_tac))
      rw [hsa, Std.bind_ok]
      by_cases hc : sa >= 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := sa) (y := 8#usize) (by scalar_tac))
        refine ⟨d, hd, ?_, by scalar_tac⟩
        have h1 : sa.val = s3.owed_start.val + ready.val := by scalar_tac
        have h2 : d.val = sa.val - 8 := by scalar_tac
        have h3 : 8 ≤ sa.val := by scalar_tac
        have h4 : sa.val < 16 := by omega
        rw [h2, ← h1, Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have h1 : sa.val = s3.owed_start.val + ready.val := by scalar_tac
        have h2 : sa.val < 8 := by
          have : ¬ (8 ≤ sa.val) := fun h => hc (by scalar_tac); omega
        exact ⟨sa, rfl, by rw [← h1, Nat.mod_eq_of_lt h2], h2⟩
    obtain ⟨idx, hidx, hidx_mod, hidx_lt⟩ := hidx_spec
    obtain ⟨item, hitem_ok, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
    obtain ⟨n_len, hn_ok, -, hn_le1514, hn_arp, hn_nd⟩ := deps.owed_len_of_spec item
    have hprep_ow : linkLayer.prepare s now =
        ok (some { len := n_len, requested := (), least := 0#usize }, s3) := by
      rw [hprep_prefix, mem_owed_ref, Std.bind_ok, h8]
      dsimp only
      rw [hidx, Std.bind_ok, hitem_ok, Std.bind_ok, hn_ok, Std.bind_ok]
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some item := by
      unfold ringElems
      rw [List.getElem?_map, List.getElem?_range hready_lt, Option.map_some]
      congr 1
      rw [← hidx_mod, LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitem_v.symm
    obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel deps hrun hkept inv hrun13 (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13)
        (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu13])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, hd13])
        ht13 inv3 hex3 hclk3 hclean13
    have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
    refine ⟨some { len := n_len, requested := (), least := 0#usize }, s3, es_all, hprep_ow, hrel_h, hat, ?_, fun hc => by cases hc⟩
    intro hd' hhd; cases hhd
    refine ⟨hn_le1514, hn_le1514, hon, ?_, hunsent_of _ hrel_h⟩
    intro out hout_len
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hex_r, hfresh_r⟩ := hrel_h
    have hmax_s3 : max s3.now.val now.val = s3.now.val :=
      Nat.max_eq_left (by rw [hs3_now]; exact hnow_le_now1)
    cases hitem_case : item with
    | Arp arp =>
      have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
      have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
      have hout60 : out.val.length = 60 := by rw [← h60, ← hn60]; exact hout_len
      obtain ⟨item', s'', hpop, hs''_st, hs''_len, hs''_eq, hsplit, hring''⟩ :=
        pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
      have hitem'_eq : item' = .Arp arp := by
        have hrl : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).length = s3.owed_len.val := by
          simp [ringElems]
        have h1 := congrArg (fun l => l[ready.val]?) hsplit
        rw [List.getElem?_append_right (by rw [List.length_take]; omega),
          List.length_take, Nat.min_eq_left (by omega), Nat.sub_self] at h1
        simp only [List.cons_append, List.getElem?_cons_zero] at h1
        rw [hring_get, hitem_case] at h1; exact Option.some.inj h1.symm
      subst hitem'_eq
      -- Since all entries at `j < ready.val` are `.Nd _`, `owedArps (take ready) = []`!
      have htake_no_arp : owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val) = [] := by
        unfold owedArps
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj_lt : j < ready.val := by rw [List.length_take] at hj; omega
        obtain ⟨out_j, hj_get, -⟩ := hready_prev j hj_lt
        have hget_take : ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val)[j]? = some (.Nd out_j) := by
          rw [List.getElem?_take_of_lt hj_lt]; exact hj_get
        rw [List.getElem?_eq_getElem hj] at hget_take
        have heq_j : ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val)[j] = .Nd out_j :=
          Option.some.inj hget_take
        rw [heq_j]
      have howed_arps_split : owedArps (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) =
          arp :: owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop (ready.val + 1)) := by
        conv_lhs => rw [hsplit]
        unfold owedArps at htake_no_arp ⊢
        rw [List.filterMap_append, htake_no_arp, List.nil_append, List.filterMap_cons]
      have howed_arps'' : owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
          owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop (ready.val + 1)) := by
        rw [hring'']
        unfold owedArps at htake_no_arp ⊢
        rw [List.filterMap_append, htake_no_arp, List.nil_append]
      have howed_nds'' : owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
          owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) := by
        rw [hring'']; conv_rhs => rw [hsplit]
        simp [owedNds, List.filterMap_append]
      have hrel_arp := inv_r.owed_arp_rel
      rw [howed_arps_split] at hrel_arp
      cases hq_ow : q_r.arp.owed with
      | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
      | cons o rest_o =>
        rw [hq_ow] at hrel_arp
        cases hrel_arp with
        | cons hrel_o hrel_rest =>
          obtain ⟨out', r, hwa, hout'_len, henc⟩ := arp_reply_step inv_r arp o hrel_o out hout60
          let q'' : _root_.Link.Calls.State := { q_r with arp := { q_r.arp with owed := rest_o } }
          have hstep_r : _root_.Link.Calls.Step c q_r (.station (.reply r (out'.val.map _root_.Link.ofWire))) q'' := by
            refine ⟨{ q_r.arp with owed := rest_o }, q_r.nd.missedDeadline, ?_, rfl, rfl, fun _ _ _ hc => by cases hc⟩
            exact ⟨o, rest_o, hq_ow, henc, rfl⟩
          have hunres_le : unresolvedCount (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) < 8 := by
            have := inv_r.unresolved_owed_lt
            rw [hring'']; conv_lhs at this => rw [hsplit]
            simp only [unresolvedCount, List.countP_append, List.countP_cons, Bool.false_eq_true, ↓reduceIte] at this ⊢
            omega
          have hs''_addr : s''.address = s3.address := by rw [hs''_eq]
          have hs''_now : s''.now = s3.now := by rw [hs''_eq]
          have hs''_len_le : s''.owed_len.val ≤ 8 := by have := inv_r.owed_len_le; omega
          have inv'' : StateInv c s'' q'' := by
            rw [hs''_eq]
            exact
              { inv_r with
                owed_start_lt := hs''_st
                owed_len_le := hs''_len_le
                unresolved_owed_lt := by rw [← hs''_eq]; exact hunres_le
                owed_arp_rel := by
                  change List.Forall₂ (ArpOwedRel (s3.address.val.map _root_.Link.ofWire))
                    (owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) rest_o
                  rw [howed_arps'']; exact hrel_rest
                owed_nd_rel := by
                  change ∃ dropped live, q_r.nd.owedNa.Perm (dropped ++ live) ∧
                    (∀ x ∈ dropped, q_r.nd.missedDeadline = true ∨
                      (q_r.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
                      (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                        Option.any (fun x => x.reach != _root_.Link.Nd.Host.Reach.incomplete) (q_r.nd.cache x.ip.src) = true) ∧
                      x.received + 1000 < s3.now.val) ∧
                    List.Forall₂ (NdNaRel c q_r s3.address) (owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) live
                  rw [howed_nds'']; exact inv_r.owed_nd_rel }
          have hex'' : TopExtra s'' q'' := by rw [hs''_eq]; exact hex_r
          have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq),
              hpop, Std.bind_ok]
            change (do let out1 ← Link.write_arp Mem s'' arp out; ok (s'', out1)) = ok (s'', out')
            have hwa'' : Link.write_arp Mem s'' arp out = ok out' := by
              unfold Link.write_arp at hwa ⊢; rw [hs''_addr]; exact hwa
            rw [hwa'', Std.bind_ok]
          let ev := _root_.Link.Calls.Ev.station (.reply r (out'.val.map _root_.Link.ofWire))
          have hrun_ev : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [ev] q'' :=
            runs_single hstep_r
          have hkept'' := kept_extend hrun_r hrun_ev hkept_r
            (xs := [.down (.unit () out'.val)])
            (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps, linkReading])
          have hon' : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) [ev]
              ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
            rw [clock_eq_max hrun_r inv_r now]
            apply deps.onTime_of_stateInv hrun_r hrun_ev inv_r inv'' (le_max_left _ _)
              (by rw [inv''.clock_eq, hs''_eq]; exact le_max_left _ _)
            intro hcl
            exact cleanAt_of_nd_eq hcl (le_refl _)
              (by change { q_r.nd with missedDeadline := false } = q_r.nd; exact nd_with_missed_false hcl.1) hcl.1
              (by rw [hs''_eq]) howed_nds''
          exact ⟨s'', out', [ev], hemit, by rw [hn60, h60]; exact hout'_len,
            ⟨q'', runs_append hrun_r hrun_ev, hkept'', inv'', hex'', hfresh_r⟩,
            at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps]), hon'⟩
    | Nd out_nd =>
      have hring_nd : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some (.Nd out_nd) := by
        rwa [hitem_case] at hring_get
      have hknown : out_nd.target_link = .Known := by
        have h := hready_at hready_lt
        rw [hring_nd] at h; exact h
      have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
        List.mem_of_getElem? hring_nd
      obtain ⟨hany, hunic, -⟩ := hpruned3 out_nd hmem_nd
      -- Note `q_r.nd.cache = q3.nd.cache` because `es_all` after `q3` only flushed ARP table (`flush_expired_clean`)!
      -- Even simpler: `inv_r.cache_eq` and `inv3.cache_eq` BOTH determine `cache` from `s3.nd.cache`!
      have hcache_eq : ∀ a, q_r.nd.cache a = q3.nd.cache a := fun a => by
        rw [inv_r.cache_eq, inv3.cache_eq]
      have hunic_r : _root_.Link.Nd.isMulticast (ip6Of out_nd.destination) = false →
          ∃ en, q_r.nd.cache (ip6Of out_nd.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out_nd.to) := by
        intro hnmc; rw [hcache_eq]; exact hunic hknown hnmc
      obtain ⟨pl, hpl, hn_val⟩ := hn_nd out_nd hitem_case
      obtain ⟨s'', out', sol, reply, opts, ip, icmp, r, q'', hpop, hwrite, hout'_len, hstep_na, inv''⟩ :=
        deps.owed_na_emit_spec inv_r ready out hready_lt out_nd hring_nd hknown hany hunic_r
          ⟨pl, hpl, by rw [← hn_val]; exact hout_len⟩
      -- Recover `hs''_eq` from `pop_owed_spec`:
      obtain ⟨_, s''_p, hpop_p, -, -, hs''_eq, -, -⟩ :=
        pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
      rw [hpop, ok.injEq, Prod.mk.injEq] at hpop_p
      obtain ⟨-, rfl⟩ := hpop_p
      have hq''_ras : q''.nd.ras = q_r.nd.ras := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hstep_na; rfl
      have hex'' : TopExtra s'' q'' :=
        ⟨fun i hi o ho ht => by rw [hs''_eq] at hi ho; exact hex_r.1 i hi o ho ht,
         fun h0 hne a ha => by rw [hs''_eq] at h0 hne ⊢; rw [hq''_ras] at ha; exact hex_r.2 h0 hne a ha⟩
      have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq),
          hpop, Std.bind_ok]
        have haddr_eq : s''.address = s3.address := by rw [hs''_eq]
        change (do let out1 ← write_header out out_nd.to s''.address IPV6; let (s_sl, index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }; let s1 ← ndwire.write out_nd s''.address s_sl; ok (s'', index_mut_back s1)) = ok (s'', out')
        rw [haddr_eq]
        cases hw1 : write_header out out_nd.to s3.address IPV6 with
        | vis _ _ => simp [hw1] at hwrite
        | div => simp [hw1] at hwrite
        | ret out1 =>
          simp only [hw1, bind_tc_ok, Std.bind_ok] at hwrite ⊢
          cases hi1 : core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } with
          | vis _ _ => simp [hi1] at hwrite
          | div => simp [hi1] at hwrite
          | ret p =>
            rcases p with ⟨sl, back⟩
            simp only [hi1, bind_tc_ok, Std.bind_ok] at hwrite ⊢
            change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (back sl1)) = ok out' at hwrite
            change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (s'', back sl1)) = ok (s'', out')
            cases hw2 : ndwire.write out_nd s3.address sl with
            | vis _ _ => simp [hw2] at hwrite
            | div => simp [hw2] at hwrite
            | ret sl1 =>
              have hw2' : ndwire.write out_nd s3.address sl = ok sl1 := hw2
              rw [hw2', Std.bind_ok, ok.injEq] at hwrite
              rw [Std.bind_ok, hwrite]
      let ev := _root_.Link.Calls.Ev.na s3.now.val sol reply opts ip icmp r (out'.val.map _root_.Link.ofWire)
      have hrun_ev : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) [ev] q'' :=
        runs_single hstep_na
      have hclean_na : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val := by
        intro hcl
        obtain ⟨-, -, pre, post, m, hona, hmiss, -, -, -, -, -, rfl⟩ := hstep_na
        have hm_f : m = false := by
          cases hm : m with
          | false => rfl
          | true =>
            exfalso; rcases hmiss.mp hm with h1 | h2
            · rw [hcl.1] at h1; cases h1
            · exact hcl.2.1 h2
        have hnod'' : ¬ ({ q_r.nd with missedDeadline := m, owedNa := pre ++ post } : _root_.Link.Calls.NdState).Overdue c s3.now.val := by
          intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
          rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · right; right; right; refine ⟨x, ?_, hrest⟩
            rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        obtain ⟨dropped', live', hperm', -, hlive'⟩ := inv''.owed_nd_rel
        obtain ⟨-, -, live, hperm, hlive⟩ := hcl
        -- Count `owedNds`: removing 1 `.Nd` entry decreases `owedNds.length` by 1, and `q''.nd.owedNa.length = q_r.nd.owedNa.length - 1`!
        obtain ⟨_, s''_q, hpop_q, -, -, -, hsplit_q, hring_q⟩ :=
          pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
        rw [hpop, ok.injEq, Prod.mk.injEq] at hpop_q; obtain ⟨rfl, rfl⟩ := hpop_q
        have hnd_len : (owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)).length + 1 =
            (owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)).length := by
          rw [hring_q]; conv_rhs => rw [hsplit_q]
          simp [owedNds, List.filterMap_append, List.length_append]; omega
        have hdl : dropped'.length = 0 := by
          have h1 : (pre ++ post).length = dropped'.length + live'.length := by
            have := hperm'.length_eq
            rw [List.length_append] at this
            rw [List.length_append, this]
            exact List.length_append
          have h2 : q_r.nd.owedNa.length = live.length := hperm.length_eq
          have h3 : q_r.nd.owedNa.length = (pre ++ post).length + 1 := by
            rw [hona]; simp [List.length_append]; omega
          have h4 := hlive'.length_eq
          have h5 := hlive.length_eq
          omega
        have hdnil : dropped' = [] := List.eq_nil_of_length_eq_zero hdl
        rw [hdnil, List.nil_append] at hperm'
        exact ⟨hm_f, hnod'', live', hperm', hlive'⟩
      obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
        finish_topRel deps hrun_r hkept_r inv_r hrun_ev (now := now)
          (xs := [.down (.unit () out'.val)])
          (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
          (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hmax_s3])
          inv'' hex'' (by rw [(step_clock hstep_na).2, hmax_s3])
          (by rw [hmax_s3]; exact hclean_na)
      exact ⟨s'', out', es_em, hemit, by change out'.val.length = n_len.val; rw [hout'_len]; exact hout_len, hrel'', hat', hon'⟩

/-- `MeetsRfc.wake` for `ArrayLink`. -/
theorem link_wake_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (hrel : TopRel c s l h) :
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨q, hrun, -, inv, -, -⟩ := hrel
  exact deps.wake_spec inv hrun

/-- `MeetsRfc.progress` for `ArrayLink` (all 4 clauses). -/
theorem link_progress_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c) :
    ∃ rank : ArrayLink → Nat,
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', TopRel c s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        TopRel c s l h → linkLayer.prepare s now = ok (none, s') →
        linkTakes.pull s' now = ok (.Nothing, s'') →
        linkLayer.wake s' = ok w → w.val ≠ U64.max →
        (_root_.Link.Calls.rfc c).clock l now < U64.max / 2 →
        (_root_.Link.Calls.rfc c).clock l now < w.val ∧
          ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) := by
  refine ⟨deps.rank, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `pull = .Taken` is impossible!
    intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · -- Clause 2: `pull = .Nothing` never increases `rank`
    intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv, hex, -⟩ := hrel
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
    by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
      obtain ⟨p, s1, -, -, hpo, -, -, -, -, -, -, -, -, -, -, -, hrank⟩ :=
        pull_owed_spec deps inv hex now
      rw [hpo, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact hrank rfl
  · -- Clause 3: `prepare = none` never increases `rank`
    intro s l h now s' hrel hprep
    obtain ⟨q, -, -, inv, hex, -⟩ := hrel
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
    have hex1 : TopExtra s1 (q.at now1.val) := topExtra_tick hex now1 hle
    have hrk1 : deps.rank s1 ≤ deps.rank s := deps.rank_advance_le s now1 hle
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
    rw [advance_spec, Std.bind_ok] at hprep
    obtain ⟨s2, q2, htm, inv2, hex2, hs2_now, hrk2⟩ : ∃ s2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        StateInv c s2 q2 ∧ TopExtra s2 q2 ∧ s2.now = now1 ∧ deps.rank s2 ≤ deps.rank s1 := by
      by_cases hge : s1.now >= s1.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, hex2, -, hs2n, -, -, -, -, -, -, hrk2⟩ :=
          deps.timers_spec inv1 hex1
        exact ⟨s2, q2, htm, inv2, hex2, hs2n, hrk2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
        exact ⟨s1, q.at now1.val, rfl, inv1, hex1, rfl, le_refl _⟩
    change (do let self2 ← (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at hprep
    simp only [htm, bind_tc_ok, Std.bind_ok] at hprep
    obtain ⟨s3, q3, hpr, inv3, hrk3⟩ : ∃ s3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        StateInv c s3 q3 ∧ deps.rank s3 ≤ deps.rank s2 := by
      by_cases hpos : s2.owed_len > 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
        have : s1.now = s2.now := hs2_now.symm; rw [this]
        obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, -, -, -, -, -, -, -, -, hrk3, -⟩ :=
          deps.prune_owed_spec inv2 hex2
        exact ⟨s3, q3, hpr, inv3, hrk3⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
        exact ⟨s2, q2, rfl, inv2, le_refl _⟩
    rw [hpr, Std.bind_ok] at hprep
    obtain ⟨ready, hready, hready_le, -, -⟩ := deps.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
    rw [hready, Std.bind_ok] at hprep
    have hreq_branch : (if s1.now < s3.arp_due then ok (none, s3)
        else fictionet_layer_link.Link.request_header Mem s3) = ok (none, s') := by
      by_cases heq : ready = s3.owed_len
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hprep
        by_cases hge : s1.now >= s3.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hprep
          obtain ⟨len, -, -, -, -, -, -, -, -, hrl, -, -⟩ := deps.nd_ready_len_spec s3 s1.now inv3.own_len_le
          rw [hrl, Std.bind_ok] at hprep
          by_cases hpos : len > 0#usize
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hprep; exact hprep
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hprep; exact hprep
      · exfalso
        rw [ite_eq_right_of_eq_false _ _ (eq_false heq), array_as_ref_eq, Std.bind_ok] at hprep
        have hlt_r : ready.val < s3.owed_len.val := by
          have : ready.val ≠ s3.owed_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
        have h8 : s3.owed.to_slice.len = 8#usize :=
          UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
        obtain ⟨idx, hidx, hidx_lt⟩ : ∃ idx : Usize, ring_at s3.owed_start ready s3.owed.to_slice.len = ok idx ∧ idx.val < 8 := by
          unfold ring_at; rw [h8]
          have hlen_le := inv3.owed_len_le; have hst_lt := inv3.owed_start_lt
          obtain ⟨sa, hsa, hsav⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s3.owed_start) (y := ready) (by scalar_tac))
          rw [hsa, Std.bind_ok]
          by_cases hc : sa >= 8#usize
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
            obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := sa) (y := 8#usize) (by scalar_tac))
            exact ⟨d, hd, by scalar_tac⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨sa, rfl, by scalar_tac⟩
        rw [hidx, Std.bind_ok] at hprep
        obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
        rw [hitem, Std.bind_ok] at hprep
        obtain ⟨n, hn, -, -, -, -⟩ := deps.owed_len_of_spec item
        rw [hn, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    by_cases hlt_a : s1.now < s3.arp_due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_a), ok.injEq, Prod.mk.injEq] at hreq_branch
      obtain ⟨-, rfl⟩ := hreq_branch
      exact Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_a)] at hreq_branch
      exact Nat.le_trans (deps.rank_request_header_none_le inv3 hreq_branch)
        (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1))
  · -- Clause 4: polling at finite wake `w` makes progress
    intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, -, inv, hex, -⟩ := hrel
    rw [clock_eq_max hrun inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w inv hex hprep hpull hwake hw_ne hhalf

/-- Full `Machines.Calls.MeetsRfc` theorem for `ArrayLink`, parameterized by `TopDeps c`. -/
theorem link_meets_rfc_inner (c : _root_.Link.Calls.Config) (deps : TopDeps c) :
    Machines.Calls.MeetsRfc linkTakes linkApi (_root_.Link.Calls.rfc c) linkReading 1514
      (fun _ _ => True) (fun _ _ => True) (TopRel c)
      (fun rq n => n = rq.bytes.val) (fun _ n => n ≤ 1514) where
  kept := fun ⟨_, _, hkept, _, _, _⟩ => hkept
  arrive := fun now b hrel => link_arrive_spec deps now b hrel
  call := fun now call hadm hrel => link_call_spec deps now call hadm hrel
  pull := fun now hrel => link_pull_spec deps now hrel
  header := fun rq hrel => link_header_spec deps rq hrel
  want := fun now rq hrel => link_want_spec deps now rq hrel
  prepare := fun now hrel => link_prepare_spec deps now hrel
  wake := fun hrel => link_wake_spec deps hrel
  progress := link_progress_spec deps

/-! ## Section 5: `#rfc_acceptance`-clean top-level theorems -/

/-- Helper extracting `own_len = 0` and `reachable_ms = rm` from a successful `Link.new`. -/
private theorem new_fields_of_ok
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (address : Std.Array Std.U8 6#usize)
    (seed : Std.U64)
    (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ethernet address seed = ok (some s₀)) :
    s₀.nd.own_len.val = 0 ∧
    ∀ rm st', nd.sample_from (seed ||| 1#u64) nd.REACHABLE_TIME_MS = ok (rm, st') →
      s₀.nd.reachable_ms = rm := by
  unfold fictionet_layer_link.Link.new at hnew
  cases hl : memory.layout config with
  | vis _ _ => simp [hl] at hnew
  | div => simp [hl] at hnew
  | ret l =>
    simp only [hl, bind_tc_ok, Std.bind_ok] at hnew
    cases hf : memory.Arenas.fit Mem arenas l with
    | vis _ _ => simp [hf] at hnew
    | div => simp [hf] at hnew
    | ret b =>
      simp only [hf, bind_tc_ok, Std.bind_ok] at hnew
      cases b with
      | false => simp at hnew
      | true =>
        simp only [↓reduceIte] at hnew
        have hrt0 : nd.REACHABLE_TIME_MS.val = 30000 := by simp [nd.REACHABLE_TIME_MS]
        obtain ⟨rm0, st0, hsam0, -⟩ :=
          sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
            (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
        obtain ⟨o1, ho1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN
            (own_clone_eq _))
        obtain ⟨c1, hc1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
            nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        obtain ⟨r1, hr1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
            nd.NO_ROUTER6 (router6_clone_eq _))
        obtain ⟨nb1, hnb1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice
            NO_NEIGHBOUR (nb_clone_eq _))
        let nd₀ : ArrayNd :=
          { own := arrayMutBack arenas.own o1
            own_len := 0#usize
            cache := arrayMutBack arenas.neighbours6 c1
            routers := arrayMutBack arenas.routers6 r1
            base_reachable_ms := nd.REACHABLE_TIME_MS
            reachable_ms := rm0
            retrans_ms := nd.RETRANS_TIMER_MS
            cur_hop_limit := 0#u8
            link_mtu := nd.MAX_ETHERNET_MTU
            dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
            loopback := .No
            solicitations := 0#u8
            solicit_at := core.num.U64.MAX
            seed := st0
            generation := 0#u64
            dests := Array.repeat 8#usize nd.NO_DEST6
            enabled := .No
            enabled_at := 0#u64
            rs_delay := 0#u64
            last_rs := .Never
            ns_unheld := .Never
            dest_next := 0#usize }
        have hnd : nd.Nd.new Mem seed arenas.own arenas.neighbours6 arenas.routers6 = ok nd₀ := by
          unfold nd.Nd.new
          simp [lift, hsam0, mem_own_mut, mem_cache_mut, mem_routers_mut, array_as_mut_eq, ho1, hc1, hr1, nd₀]
        simp [hnd, mem_nb_mut, array_as_mut_eq, hnb1] at hnew
        subst hnew
        refine ⟨rfl, fun rm st' hsam => ?_⟩
        rw [hsam0, ok.injEq, Prod.mk.injEq] at hsam
        exact hsam.1

/-- Top-level `#rfc_acceptance`-clean refinement theorem for `Link.new`:
every valid configuration constructs a `Link<Arrays>` satisfying `MeetsRfc` against
`Link.Calls.rfc` with an RFC-compliant `ReachableTimeOk 30000 reachable`, and every
oversized configuration returns `ok none`. -/
theorem link_meets_rfc_of_deps
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (address : Std.Array Std.U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf! address) = false)
    (seed : Std.U64)
    (hdeps : ∀ reachable : Nat, _root_.Link.Nd.Host.ReachableTimeOk 30000 reachable →
      TopDeps (linkCfg! address individual reachable)) :
    ∃ result,
      fictionet_layer_link.Link.new memInst! config arenas .Ethernet address seed = ok result ∧
      match result with
      | some s₀ =>
          ∃ reachable : Nat,
            _root_.Link.Nd.Host.ReachableTimeOk 30000 reachable ∧
            ∃ Rel,
              Machines.Calls.MeetsRfc linkTakes! linkApi!
                (_root_.Link.Calls.rfc (linkCfg! address individual reachable))
                linkReading! 1514
                (fun _ _ => True) (fun _ _ => True) Rel
                (fun rq n => n = rq.bytes.val) (fun _ n => n ≤ 1514) ∧
              Rel s₀ [] []
      | none => ¬ validCfg! config := by
  by_cases hfit : validCfg! config
  · obtain ⟨s₀, hnew, hrok, q₀, hrun₀, hkept₀, inv₀⟩ :=
      new_refines_init config arenas address seed hfit individual
    obtain ⟨hown0, -⟩ := new_fields_of_ok config arenas address seed s₀ hnew
    have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual s₀.nd.reachable_ms.val) := by
      generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
      cases hrun₀ with
      | nil h => exact h
      | snoc _ _ => simp at hl
    have hex₀ : TopExtra s₀ q₀ :=
      ⟨fun i hi => by omega, fun _ _ a ha => by rw [hq0_eq] at ha; simp [_root_.Link.Calls.State.initial] at ha⟩
    have hfresh₀ : ∀ ea ∈ q₀.arp.table, q₀.arp.clock < ea.2 + (linkCfg address individual s₀.nd.reachable_ms.val).station.timeout := by
      intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
    refine ⟨some s₀, hnew, s₀.nd.reachable_ms.val, hrok,
      TopRel (linkCfg address individual s₀.nd.reachable_ms.val), ?_,
      ⟨q₀, hrun₀, hkept₀, inv₀, hex₀, hfresh₀⟩⟩
    rw [linkTakes_macro_eq, linkApi_macro_eq, linkReading_macro_eq, linkCfg_macro_eq]
    exact link_meets_rfc_inner _ (hdeps s₀.nd.reachable_ms.val hrok)
  · exact ⟨none, new_refines_none config arenas address seed hfit, hfit⟩

/-- Direct `Machines.Calls.RefinesRfc` packaging over `Cfg = Config × Arenas × IndividualMac × Seed`,
with `#rfc_acceptance`-clean statement (zero constants from `layers/link/verification/`). -/
theorem link_refines_rfc_of_deps
    (hdeps : ∀ (address : Std.Array Std.U8 6#usize)
      (individual : _root_.Link.Eth.isGroup (macOf! address) = false)
      (reachable : Nat),
      _root_.Link.Nd.Host.ReachableTimeOk 30000 reachable →
      TopDeps (linkCfg! address individual reachable)) :
    Machines.Calls.RefinesRfc
      (Cfg := fictionet_layer_link.memory.Config × arrayArenas! ×
        { address : Std.Array Std.U8 6#usize // _root_.Link.Eth.isGroup (macOf! address) = false } ×
        Std.U64)
      (fun cfg => fictionet_layer_link.Link.new memInst! cfg.1 cfg.2.1 .Ethernet cfg.2.2.1.1 cfg.2.2.2)
      linkTakes!
      linkApi!
      (fun cfg => _root_.Link.Calls.rfc (linkCfg! cfg.2.2.1.1 cfg.2.2.1.2
        (match (fictionet_layer_link.nd.sample_from (cfg.2.2.2 ||| 1#u64) fictionet_layer_link.nd.REACHABLE_TIME_MS).match with
         | .ok (rm, _) => rm.val
         | _ => 30000)))
      linkReading!
      1514
      (fun _ _ => True)
      (fun _ _ => True)
      (fun cfg => validCfg! cfg.1)
      (fun rq n => n = rq.bytes.val)
      (fun _ n => n ≤ 1514) := by
  let reachOf : Std.U64 → Nat := fun seed =>
    match (fictionet_layer_link.nd.sample_from (seed ||| 1#u64) fictionet_layer_link.nd.REACHABLE_TIME_MS).match with
    | .ok (rm, _) => rm.val
    | _ => 30000
  have hrok_of : ∀ seed : U64, _root_.Link.Nd.Host.ReachableTimeOk 30000 (reachOf seed) := by
    intro seed
    have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by unfold nd.REACHABLE_TIME_MS; rfl
    obtain ⟨rm, st', hsam, hrok⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
      (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
    simp only [reachOf, hsam, Result.match]
    rwa [hrt] at hrok
  rw [linkTakes_macro_eq, linkApi_macro_eq, linkReading_macro_eq]
  refine ⟨fun cfg => TopRel (linkCfg cfg.2.2.1.1 cfg.2.2.1.2 (reachOf cfg.2.2.2)), ?_, ?_⟩
  · intro cfg
    dsimp only
    rw [linkCfg_macro_eq]
    exact link_meets_rfc_inner _ (hdeps cfg.2.2.1.1 cfg.2.2.1.2 (reachOf cfg.2.2.2) (hrok_of cfg.2.2.2))
  · intro ⟨config, arenas, ⟨address, individual⟩, seed⟩
    by_cases hfit : validCfg! config
    · obtain ⟨s₀, hnew, hrok, q₀, hrun₀, hkept₀, inv₀⟩ :=
        new_refines_init config arenas address seed hfit individual
      obtain ⟨hown0, hrm_of⟩ := new_fields_of_ok config arenas address seed s₀ hnew
      have hrm_eq : s₀.nd.reachable_ms.val = reachOf seed := by
        have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by unfold nd.REACHABLE_TIME_MS; rfl
        obtain ⟨rm, st', hsam, -⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
          (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
        simp only [reachOf, hsam, Result.match]
        exact congrArg UScalar.val (hrm_of rm st' hsam)
      have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual s₀.nd.reachable_ms.val) := by
        generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
        cases hrun₀ with
        | nil h => exact h
        | snoc _ _ => simp at hl
      have hex₀ : TopExtra s₀ q₀ :=
        ⟨fun i hi => by omega, fun _ _ a ha => by rw [hq0_eq] at ha; simp [_root_.Link.Calls.State.initial] at ha⟩
      have hfresh₀ : ∀ ea ∈ q₀.arp.table, q₀.arp.clock < ea.2 + (linkCfg address individual s₀.nd.reachable_ms.val).station.timeout := by
        intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
      refine ⟨some s₀, hnew, ?_⟩
      dsimp only
      rw [← hrm_eq]
      exact ⟨q₀, hrun₀, hkept₀, inv₀, hex₀, hfresh₀⟩
    · exact ⟨none, new_refines_none config arenas address seed hfit, hfit⟩

end LinkLayerTop

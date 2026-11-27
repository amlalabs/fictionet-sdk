import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerProgress
import LinkLayerBareIp
import LinkLayerWakeProgress
import LinkStationSend
import LinkNdHostRfc
import LinkRfc
import RfcFormLinkCalls
import RfcFormLinkReading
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
      false)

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
    obtain ⟨-, -, -, -, hle, -, rfl⟩ := hs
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
  | holdBack => obtain ⟨-, rfl⟩ := hs; rfl
  | forget _ _ => obtain ⟨-, -, rfl⟩ := hs; rfl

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
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := hs; rfl
  | tick t => obtain ⟨hle, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nd _ _ t _ _ out _ =>
    obtain ⟨hle, -, -, -, -, _, -, hrest⟩ := hs
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    obtain ⟨hle, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dropUnresolvedNa t _ =>
    obtain ⟨hle, -, _, _, _, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | expireUnresolvedAnycastNa t _ =>
    obtain ⟨hle, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | ns t _ _ _ _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nsUnsendable t _ _ =>
    obtain ⟨hle, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadNs t _ _ _ _ _ _ =>
    obtain ⟨hle, -, -, _, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadEnd t _ =>
    obtain ⟨hle, _, -, -, _, _, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | rs t _ _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nud t _ _ =>
    obtain ⟨hle, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | resolve t _ =>
    obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | send6 t f hop _ _ =>
    obtain ⟨hle, -, -, -, -, -, -, -, _, -, hrest⟩ := hs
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
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact ⟨hle, rfl⟩
  | confirm t _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨hle, rfl⟩
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hs; rfl
  | deviceRefusedSend _ _ _ => subst hs; rfl
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hs; rfl
    | reply _ _ => obtain ⟨_, _, hst, -, rfl, -⟩ := hs; exact station_step_clock hst
    | request _ _ _ _ _ => obtain ⟨_, _, hst, -, rfl, -⟩ := hs; exact station_step_clock hst
    | na _ _ _ _ _ _ _ _ => obtain ⟨hle, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | ns _ _ _ _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | dadNs _ _ => obtain ⟨hle, -, -, _, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | rs _ _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | up _ =>
    obtain ⟨_, _, -, rfl⟩ := hs; rfl
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hs; rfl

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

/-- The 5 Router Solicitation scheduling fields of `ArrayNd`. -/
def rsFields (n : ArrayNd) : U8 × U64 × U64 × U64 × When :=
  (n.solicitations, n.solicit_at, n.enabled_at, n.rs_delay, n.last_rs)

/-- Exact `solicit_at` invariant matching `discovery.rs`: whenever Router Solicitation is
scheduled (`solicit_at ≠ U64.MAX`), `solicit_at` equals `activeAt (enabled_at + rs_delay)`
before the first RS, or `activeAt (last_rs + 4000)` after the 1st/2nd RS. -/
def SolicitAtInv (s : ArrayLink) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX →
    (s.nd.solicitations = 0#u8 ∧
      s.nd.solicit_at.val = activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val)) ∨
    (0 < s.nd.solicitations.val ∧ s.nd.solicitations.val < 3 ∧
      ∃ l : U64, s.nd.last_rs = .At l ∧
        s.nd.solicit_at.val = activeAt (l.val + 4000))

theorem solicitAtInv_of_rsFields {s s' : ArrayLink} (h : rsFields s'.nd = rsFields s.nd)
    (hsol : SolicitAtInv s) : SolicitAtInv s' := by
  unfold rsFields at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro hne
  rw [h1, h2, h3, h4, h5]
  exact hsol (h2 ▸ hne)

theorem solicitAtInv_tick {s : ArrayLink} (hsol : SolicitAtInv s) (now' : U64) :
    SolicitAtInv { s with now := now' } := hsol

/-- Clean non-overdue state at time `t` (no missed deadline, not overdue, no dropped NAs). -/
def CleanAt (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  q.nd.missedDeadline = false ∧
  ¬ q.nd.Overdue c t ∧
  ∃ live, q.nd.owedNa.Perm live ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live

/-- The concrete `Rel` predicate used to prove `MeetsRfc` for `ArrayLink`.
Includes `SolicitAtInv s` and `∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout`
so that untimed `header` `.Never .LocalNetwork` holds at every `now : U64` without emitting
timed flushes. -/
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
    SolicitAtInv s ∧
    (∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout)

/-- Pure `NdState.Overdue` is invariant when `missedDeadline` changes. -/
theorem overdue_with_missedDeadline (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (m : Bool) (t : Nat) :
    ({ n with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t :=
  Iff.rfl

/-- `LinkLayerProgress.onTime_of_stateInv` packaged in terms of `CleanAt`. -/
theorem onTime_of_cleanAt {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hclean : CleanAt c s q t' → CleanAt c s' q' t) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  LinkLayerProgress.onTime_of_stateInv hrun hrun_es inv inv' hclk_pre hclk_post
    (fun hnm hnod live hperm hlive => hclean ⟨hnm, hnod, live, hperm, hlive⟩)

/-- Any `StateInv` state at `s'.now ≤ t` with `missedDeadline = false` and `¬ Overdue c t`
automatically has `dropped = []`, hence satisfies `CleanAt c s' q' t`. -/
theorem cleanAt_of_not_overdue {c : _root_.Link.Calls.Config} {s' : ArrayLink}
    {q' : _root_.Link.Calls.State} {t : Nat}
    (inv' : StateInv c s' q') (hle : s'.now.val ≤ t)
    (hnm' : q'.nd.missedDeadline = false) (hnod' : ¬ q'.nd.Overdue c t) :
    CleanAt c s' q' t := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv'.owed_nd_rel
  have hdnil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hx : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      rcases hdrop x hx with hmd | ⟨hany, hready, hlt⟩
      · rw [hnm'] at hmd; cases hmd
      · apply hnod'
        refine ⟨inv'.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_⟩)))⟩
        · exact hperm.mem_iff.mpr (List.mem_append_left _ hx)
        · have h1000 : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
          rw [h1000]; omega
  rw [hdnil, List.nil_append] at hperm
  exact ⟨hnm', hnod', live, hperm, hlive⟩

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

/-- `CleanAt` is preserved by any state update that leaves `q.nd` (except `missedDeadline`),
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

/-- The frame-producing events of a run are not Duplicate Address Detection
solicitations: a refused one of those changes nothing but its refusal time (it
is not counted, `StepOwn`), so it is not the refusal of an `emit`. -/
def FramesNotDad (c : _root_.Link.Calls.Config) (es : List _root_.Link.Calls.Ev) : Prop :=
  ∀ e ∈ es, (_root_.Link.Calls.rfc c).down e ≠ [] →
    ∀ t a opts ip icmp r w, e ≠ .dadNs t a opts ip icmp r w

theorem max3_add_lt {a b c d t : Nat} (h : max (max a b) c + d < t) : a + d < t ∧ c + d < t := by
  omega

theorem max_add_lt_left {a c d t : Nat} (h : max a c + d < t) : a + d < t := by
  omega

theorem max3_mid_add_lt {a b c d t : Nat} (h : max (max a b) c + d < t) : b + d < t := by
  omega

theorem nd_with_missed_false {n : _root_.Link.Calls.NdState} (h : n.missedDeadline = false) :
    { n with missedDeadline := false } = n := by
  cases n; simp only at h; subst h; rfl

/-- Any single frame-emission step (`below = []`, `above = []`, `up = []`, `down = [.frame w]`,
`time = some t`) preserves `CleanAt` at `t` when `StateInv c s' q'` holds. -/
theorem emit_frame_step_preserves_cleanAt {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} {ev : _root_.Link.Calls.Ev}
    {w : _root_.Link.Bytes} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q ev q')
    (hb : (_root_.Link.Calls.rfc c).below ev = [])
    (ha : (_root_.Link.Calls.rfc c).above ev = [])
    (hu : (_root_.Link.Calls.rfc c).up ev = [])
    (hd : (_root_.Link.Calls.rfc c).down ev = [.frame w])
    (ht : (_root_.Link.Calls.rfc c).time ev = some t)
    (inv' : StateInv c s' q')
    (hcl : CleanAt c s q t) :
    CleanAt c s' q' t := by
  have hs'_now : s'.now.val = t := by
    have hclk := step_clock hstep
    rw [ht] at hclk
    rw [← inv'.clock_eq, hclk.2]
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hcl.1] at h1; cases h1
      · exact hcl.2.1 h2
  have hclean_nd : q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t := by
    cases ev with
    | station se =>
      cases se with
      | request t0 _ _ _ _ =>
        simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at ht
        subst ht
        obtain ⟨_, m, -, hm, rfl, -⟩ := hstep
        exact ⟨hm_false m hm, hcl.2.1⟩
      | reply _ _ =>
        simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at ht
      | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _
      | send _ _ | flush _ _ _ | taken | holdBack | forget _ _ =>
        simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
    | na t0 sol reply opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      obtain ⟨-, -, -, pre, post, m, hona, hm, -, -, -, -, -, rfl⟩ := hstep
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left; refine ⟨x, ?_, hrest⟩
        rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | ns t0 target act opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      obtain ⟨-, -, -, -, -, -, -, m, hm, rfl⟩ := hstep
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | ⟨a, en, hc, hcas⟩ | ⟨a, act', hmem, hlt⟩ | h4 | h5
      · exact Or.inl h1
      · right; left; refine ⟨a, en, hc, ?_⟩
        by_cases hat : a = target
        · subst hat
          rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> (simp only [↓reduceIte] at hlt; omega)
        · rcases hcas with ⟨hr, hlt⟩ | ⟨hr, hnm, hnu, hlt⟩
          · simp only [hat, ↓reduceIte] at hlt; exact Or.inl ⟨hr, hlt⟩
          · simp only [hat, ↓reduceIte] at hlt
            refine Or.inr ⟨hr, fun h => hnm ?_, fun h => hnu ?_, hlt⟩
            · have hne : (a, _root_.Link.Nd.Host.Action.multicastNs) ≠ (target, act) := fun e => hat (congrArg Prod.fst e)
              exact (List.mem_erase_of_ne hne).mpr h
            · have hne : (a, _root_.Link.Nd.Host.Action.unicastNs) ≠ (target, act) := fun e => hat (congrArg Prod.fst e)
              exact (List.mem_erase_of_ne hne).mpr h
      · right; right; left
        by_cases hat : a = target
        · subst hat; exfalso; simp only [↓reduceIte] at hlt; omega
        · simp only [hat, ↓reduceIte] at hlt
          exact ⟨a, act', List.mem_of_mem_erase hmem, hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | dadNs t0 a opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      obtain ⟨-, -, -, d, htest, hlt_tr, -, -, -, -, m, hm, rfl⟩ := hstep
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · left
        by_cases hxa : x = a
        · subst hxa; exfalso
          simp only [_root_.Link.Calls.NdState.setTest, ↓reduceIte,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.getD_some] at hcas
          have hmax_le := Nat.le_max_left (t0 + q.nd.vars.retransTimer) q.nd.retransChangedAt
          rcases hcas with ⟨_, hlt⟩ | ⟨_, hlt⟩
          · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
              ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (max3_add_lt hlt).1)
          · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
              ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (max_add_lt_left hlt))
        · have htx0 : q.nd.test x = some d' := by
            dsimp only [_root_.Link.Calls.NdState.test, _root_.Link.Calls.NdState.setTest] at htx ⊢
            rw [List.findSome?_map] at htx
            rw [← htx]; congr 1
            funext o; dsimp only [Function.comp_def]
            by_cases hoa : o.address = a
            · cases o.status <;> simp [hoa, Ne.symm hxa]
            · simp [hoa]
          refine ⟨x, d', htx0, ?_⟩
          simp only [_root_.Link.Calls.NdState.setTest, hxa, ↓reduceIte,
            _root_.Link.Calls.NdState.dadRetryAt] at hcas ⊢
          exact hcas
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left
        refine ⟨sol, hsol, ?_, hready, hlt⟩
        simp only [_root_.Link.Calls.NdState.setTest, List.any_map] at hany
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨o, ho, hp⟩ := hany
        refine ⟨o, ho, ?_⟩
        by_cases hoa : o.address = a
        · cases hst : o.status <;> simpa [Function.comp_def, hoa, hst] using hp
        · simpa [Function.comp_def, hoa] using hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | rs t0 opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      obtain ⟨-, -, -, -, -, -, m, hm, rfl⟩ := hstep
      exact ⟨hm_false m hm, hcl.2.1⟩
    | ipv6DisabledDrop _ _ | tick _ | nd _ _ _ _ _ _ _ | dropUnresolvedNa _ _
    | expireUnresolvedAnycastNa _ _ | nsUnsendable _ _ _ | dadEnd _ _ | nud _ _ _
    | resolve _ _ | send6 _ _ _ _ _ | collect _ _ | collectDest _ | collectRouter _ _
    | routerExpires _ _ | age _ _ _ | address4 _ | request _ _ _ _ | confirm _ _
    | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _
    | deviceRefusedOwn _ _ | up _ | bareIpIn _ _ | bareIpOut _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
  exact cleanAt_of_not_overdue inv' (le_of_eq hs'_now) hclean_nd.1 hclean_nd.2

/-- Under `StateInv c s q`, `(q.nd.own.map (·.address)).Nodup`. -/
theorem own_nodup_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    (q.nd.own.map (·.address)).Nodup := by
  rw [inv.own_eq]
  have hnd := inv.own_nodup
  generalize s.nd.own.val.take s.nd.own_len.val = xs at hnd ⊢
  induction xs with
  | nil => simp
  | cons o os ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    cases hs : o.state <;> simp only [List.filterMap_cons, hs]
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨o', ho', haddr⟩ := hmem
      rw [List.mem_filterMap] at ho'
      obtain ⟨x, hx, hfx⟩ := ho'
      apply hnd.1
      rw [List.mem_map]
      refine ⟨x, hx, ?_⟩
      cases hxs : x.state <;> simp only [hxs, Option.some.injEq, reduceCtorEq] at hfx
      · subst hfx; exact ip6Of_inj haddr
      · subst hfx; exact ip6Of_inj haddr
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨o', ho', haddr⟩ := hmem
      rw [List.mem_filterMap] at ho'
      obtain ⟨x, hx, hfx⟩ := ho'
      apply hnd.1
      rw [List.mem_map]
      refine ⟨x, hx, ?_⟩
      cases hxs : x.state <;> simp only [hxs, Option.some.injEq, reduceCtorEq] at hfx
      · subst hfx; exact ip6Of_inj haddr
      · subst hfx; exact ip6Of_inj haddr
    · exact ih'

/-- Every entry `(x, act) ∈ q.nd.owedNs` matches `q.nd.cache x`'s reachability state. -/
def OwedNsMatchesCache (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ x act, (x, act) ∈ n.owedNs →
    ∃ en, n.cache x = some en ∧
      ((act = .multicastNs ∧ en.reach = .incomplete) ∨
       (act = .unicastNs ∧ en.reach = .probe))

theorem owedNsMatchesCache_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    OwedNsMatchesCache q.nd := by
  intro x act hmem
  have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
  rw [List.mem_filterMap] at hmem_f
  obtain ⟨n, hn_mem, hfn⟩ := hmem_f
  by_cases hnz : n.address = 0#u128
  · simp [hnz] at hfn
  · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
    simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hfn
    have hcf := inv.cache_fields n hn_mem hnz
    have hcache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
      rw [inv.cache_eq]
      obtain ⟨i, hi, hn_eq⟩ := List.getElem_of_mem hn_mem
      have h8 : s.nd.cache.val.length = 8 := s.nd.cache.property
      have hsplit : s.nd.cache.val = s.nd.cache.val.take i ++ n :: s.nd.cache.val.drop (i + 1) := by
        rw [← hn_eq, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
      have hnone : (s.nd.cache.val.take i).find?
          (fun y => y.address != 0#u128 && decide (ip6Of y.address = ip6Of n.address)) = none := by
        rw [List.find?_eq_none]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hj_lt : j < i := by rw [List.length_take] at hj; omega
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro hyz hip
        have hgy : s.nd.cache.val[j]? = some ((s.nd.cache.val.take i)[j]'hj) := by
          rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
        have hgi : s.nd.cache.val[i]? = some n := by
          rw [List.getElem?_eq_getElem hi, hn_eq]
        exact inv.cache_nodup j i (by omega) (by omega) (by omega) _ _ hgy hgi
          hyz hnz (ip6Of_inj hip)
      rw [hsplit, List.find?_append, hnone]
      simp [hnz]
    cases hwn : n.want_ns with
    | Nothing => rw [hwn] at hfn; cases hfn
    | Multicast =>
      rw [hwn] at hfn; simp only [readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      have hr := hcf.2.2.2.2.2.1 hwn
      exact ⟨readEntry n.entry, hcache_n, Or.inl ⟨rfl, by simp [readEntry, readReach, hr]⟩⟩
    | Unicast =>
      rw [hwn] at hfn; simp only [readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      have hne_inc := hcf.2.2.2.2.1 hwn
      have hreach := (hcf.2.2.2.2.2.2.1 (by rw [hwn]; intro hc; cases hc)).2
      have hprobe : n.entry.reach = .Probe := hreach.resolve_left hne_inc
      exact ⟨readEntry n.entry, hcache_n, Or.inr ⟨rfl, by simp [readEntry, readReach, hprobe]⟩⟩

/-- Every `SilentAt c t` step preserves `missedDeadline = false ∧ ¬ Overdue c t ∧
(q.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q.nd`. -/
theorem silentAt_step_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hsil : LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  obtain ⟨hb, ha, hu, hd, ht⟩ := hsil
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod h2
  cases e with
  | station se =>
    cases se with
    | flush t0 e0 a0 =>
      have ht0 : t0 = t := by
        rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at h
        exact h
      subst t0
      obtain ⟨_, m, -, hm, rfl, -⟩ := hstep
      exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _ | reply _ _ | send _ _ | request _ _ _ _ _ | taken =>
      simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
    | holdBack | forget _ _ =>
      obtain ⟨_, m, -, hm, rfl, -⟩ := hstep
      subst hm
      exact ⟨hnm, hnod, hnd_own, hmatch⟩
  | tick t0 =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, m, hm, rfl⟩ := hstep
    exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩
  | collectDest d =>
    subst hstep; exact ⟨hnm, hnod, hnd_own, hmatch⟩
  | collect t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, en, m, hc, hreach, hm, rfl⟩ := hstep
    have hmatch' : OwedNsMatchesCache ({ q.nd.setEntry t a none false with missedDeadline := m }) := by
      intro x act hx
      simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hx
      by_cases hxa : x = a
      · subst hxa; simp at hx
      · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte]
        exact hmatch x act hx.1
    refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl h1
    · right; left
      by_cases hxa : x = a
      · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hcx hcas
        exact ⟨x, en', hcx, hcas⟩
    · right; right; left
      simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem
      by_cases hxa : x = a
      · subst hxa; simp at hmem
      · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte] at hlt
        exact ⟨x, act, hmem.1, hlt⟩
    · right; right; right; left
      refine ⟨sol, hsol, hany, ?_, hlt⟩
      rcases hready with hu0 | hres
      · exact Or.inl hu0
      · right
        by_cases hxa : sol.ip.src = a
        · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hres
        · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hres
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | collectRouter t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, m, hm, rfl⟩ := hstep
    exact ⟨hm_false m hm, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hnd_own, hmatch⟩
  | routerExpires t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, _, -, -, m, hm, rfl⟩ := hstep
    exact ⟨hm_false m hm, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hnd_own, hmatch⟩
  | dropUnresolvedNa t0 sol =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, pre, post, m, hona, hm, -, -, -, rfl⟩ := hstep
    refine ⟨hm_false m hm, ?_, hnd_own, hmatch⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right; left; refine ⟨x, ?_, hrest⟩
      rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | expireUnresolvedAnycastNa t0 sol =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, pre, post, m, hona, hm, -, -, -, -, rfl⟩ := hstep
    refine ⟨hm_false m hm, ?_, hnd_own, hmatch⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right; left; refine ⟨x, ?_, hrest⟩
      rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | nsUnsendable t0 target act =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, -, -, m, hm, rfl⟩ := hstep
    have hmatch' : OwedNsMatchesCache
        { q.nd with
          owedNs := q.nd.owedNs.erase (target, act),
          sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x,
          since := fun x => if x = target then t else q.nd.since x,
          missedDeadline := m } :=
      fun x act' hx => hmatch x act' (List.mem_of_mem_erase hx)
    refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨a, en, hc, hcas⟩ | ⟨a, act', hmem, hlt⟩ | h4 | h5
    · exact Or.inl h1
    · right; left; refine ⟨a, en, hc, ?_⟩
      by_cases hat : a = target
      · subst hat
        have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
        rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> (simp only [↓reduceIte] at hlt; omega)
      · rcases hcas with ⟨hr, hlt⟩ | ⟨hr, hnm', hnu', hlt⟩
        · simp only [hat, ↓reduceIte] at hlt; exact Or.inl ⟨hr, hlt⟩
        · simp only [hat, ↓reduceIte] at hlt
          refine Or.inr ⟨hr, fun h => hnm' ?_, fun h => hnu' ?_, hlt⟩
          · exact (List.mem_erase_of_ne (fun e => hat (congrArg Prod.fst e))).mpr h
          · exact (List.mem_erase_of_ne (fun e => hat (congrArg Prod.fst e))).mpr h
    · right; right; left
      by_cases hat : a = target
      · subst hat; simp only [↓reduceIte] at hlt
        omega
      · simp only [hat, ↓reduceIte] at hlt
        exact ⟨a, act', List.mem_of_mem_erase hmem, hlt⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | dadEnd t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, d, htest, -, n', m, hends, hm, rfl⟩ := hstep
    obtain ⟨own', reports, ⟨dis_f, -, hrep_eq, hown'_eq⟩, hn'_eq⟩ := hends
    dsimp only at hown'_eq hn'_eq
    have hdis_false : (reports.any fun | .duplicate _ d => d | _ => false) = false := by
      rw [hrep_eq]; simp [_root_.Link.Nd.Host.DadVerdict.report]
    have hmap_own' : own'.map (·.address) = q.nd.own.map (·.address) := by
      rw [hown'_eq, List.map_map]
      have hfn : ((fun x : _root_.Link.Nd.Host.OwnAddress => x.address) ∘
          fun o => if o.address = a then { o with status := .assigned false } else o) = (·.address) := by
        funext o; dsimp only [Function.comp_def]; by_cases hoa : o.address = a <;> simp [hoa]
      rw [hfn]
    have hm_f : m = false := hm_false m hm
    cases hdis0 : q.nd.ipv6Disabled with
    | true =>
      simp only [hrep_eq, _root_.Link.Nd.Host.DadVerdict.report, Option.toList_some,
        List.any_cons, List.any_nil, Bool.or_false, hdis0, Bool.true_or, ↓reduceIte] at hn'_eq
      subst hn'_eq
      refine ⟨by simp [hnm, hm_f], fun hod => by simp [_root_.Link.Calls.NdState.Overdue] at hod,
        ?_, fun _ _ hx => by simp at hx⟩
      have hnd' : (own'.map (·.address)).Nodup := by rw [hmap_own']; exact hnd_own
      exact hnd'.sublist ((List.filter_sublist).map _)
    | false =>
      simp only [hrep_eq, _root_.Link.Nd.Host.DadVerdict.report, Option.toList_some,
        List.any_cons, List.any_nil, Bool.or_false, hdis0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hn'_eq
      subst hn'_eq
      refine ⟨by simp [hnm, hm_f], ?_, by simpa [hmap_own'] using hnd_own, hmatch⟩
      intro hod; apply hnod; refine ⟨hdis0, ?_⟩
      rcases hod.2 with ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · left
        have htx0 : q.nd.test x = some d' := by
          dsimp only [_root_.Link.Calls.NdState.test] at htx ⊢
          rw [hown'_eq, List.findSome?_map] at htx
          by_cases hxa : x = a
          · exfalso
            rw [List.findSome?_eq_some_iff] at htx
            obtain ⟨_, o, _, -, ho, -⟩ := htx
            dsimp only [Function.comp_def] at ho
            by_cases hoa : o.address = a
            · simp [hoa, hxa] at ho
            · simp [hoa, show o.address ≠ x from fun h => hoa (h.trans hxa)] at ho
          · rw [← htx]; congr 1
            funext o; dsimp only [Function.comp_def]
            by_cases hoa : o.address = a
            · simp [hoa, Ne.symm hxa]
            · simp [hoa]
        exact ⟨x, d', htx0, hcas⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left
        refine ⟨sol, hsol, ?_, hready, hlt⟩
        rw [hown'_eq, List.any_map] at hany
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨o, ho, hp⟩ := hany
        refine ⟨o, ho, ?_⟩
        by_cases hoa : o.address = a <;> simpa [Function.comp_def, hoa] using hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | nud t0 a ev =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, hev, -, m, hm, rfl⟩ := hstep
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) ev
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match ev with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    have hnud_both : ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
      have hsame : ∀ (hs : r = (q.nd.cache a, [])),
          (∀ x, n2.cache x = q.nd.cache x) ∧
          (∀ x, x ≠ a → n2.since x = q.nd.since x) ∧
          (n2.since a = q.nd.since a ∨ n2.since a = t) ∧
          n2.owedNs = q.nd.owedNs ∧ n2.owedNa = q.nd.owedNa := by
        intro hs
        have hc_eq : ∀ x, n2.cache x = q.nd.cache x := by
          intro x
          have h1 : n1.cache x = q.nd.cache x := by
            simp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs]
            by_cases hxa : x = a <;> simp [hxa]
          cases ev <;> exact h1
        have hns_eq : n2.owedNs = q.nd.owedNs := by
          have h1 : n1.owedNs = q.nd.owedNs := by
            simp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs,
              List.filter_nil, List.map_nil, List.append_nil]
            apply List.filter_eq_self.mpr
            intro ⟨x, act'⟩ hmem
            by_cases hxa : x = a
            · subst hxa
              obtain ⟨en, hce, hcas⟩ := hmatch x act' hmem
              rw [hce]
              rcases hcas with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> simp [hr]
            · simp [hxa]
          cases ev <;> exact h1
        have hna_eq : n2.owedNa = q.nd.owedNa := by
          cases ev <;> simp [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, List.contains_nil]
        have hs_x : ∀ x, x ≠ a → n2.since x = q.nd.since x := by
          intro x hxa
          cases ev <;> simp [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, hxa]
        have hs_a : n2.since a = q.nd.since a ∨ n2.since a = t := by
          cases ev with
          | retransTimeout _ => exact Or.inr (by simp [n2])
          | _ =>
            left
            simp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hs, ↓reduceIte]
            cases hc0 : q.nd.cache a <;> simp
        exact ⟨hc_eq, hs_x, hs_a, hns_eq, hna_eq⟩
      have hfrom_same : r = (q.nd.cache a, []) → ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
        intro hs
        obtain ⟨hc_eq, hs_x, hs_a, hns_eq, hna_eq⟩ := hsame hs
        refine ⟨?_, fun x act' hx => by rw [hc_eq]; exact hmatch x act' (hns_eq ▸ hx)⟩
        intro hod; apply hnod; refine ⟨by cases ev <;> exact hod.1, ?_⟩
        rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
        · exact Or.inl (by cases ev <;> exact h1)
        · rw [hc_eq] at hcx
          by_cases hxa : x = a
          · subst hxa
            rcases hs_a with hsa | hsa
            · right; left; refine ⟨x, en', hcx, ?_⟩
              rw [hsa, hns_eq] at hcas; cases ev <;> exact hcas
            · exfalso; rw [hsa] at hcas
              have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
              rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
              · omega
              · cases ev <;> (dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega)
          · right; left; refine ⟨x, en', hcx, ?_⟩
            rw [hs_x x hxa, hns_eq] at hcas; cases ev <;> exact hcas
        · rw [hns_eq] at hmem
          by_cases hxa : x = a
          · subst hxa
            rcases hs_a with hsa | hsa
            · right; right; left; rw [hsa] at hlt; cases ev <;> exact ⟨x, act', hmem, hlt⟩
            · exfalso; rw [hsa] at hlt
              cases ev <;> (dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega)
          · right; right; left; rw [hs_x x hxa] at hlt; cases ev <;> exact ⟨x, act', hmem, hlt⟩
        · right; right; right; left
          rw [hna_eq] at hsol
          have hready0 : _root_.Link.Nd.isUnspecified sol.ip.src = true ∨
              (q.nd.cache sol.ip.src).any (·.reach != .incomplete) = true := by
            rcases hready with hu0 | hres
            · exact Or.inl hu0
            · exact Or.inr (by rwa [hc_eq] at hres)
          exact ⟨sol, hsol, (by cases ev <;> exact hany), hready0, hlt⟩
        · obtain ⟨a5, d5, h5a, h5b⟩ := h5
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
          cases ev <;> simpa [n2, n1, hs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
      -- Handle actual state transitions
      cases hc0 : q.nd.cache a with
      | none =>
        apply hfrom_same
        rcases hev with rfl | rfl | ⟨rfl, -, -⟩ <;> simp [r, hc0, _root_.Link.Nd.Host.nudStep]
      | some en0 =>
        rcases hev with rfl | rfl | ⟨rfl, -, -⟩
        · -- `reachableTimeout`: only `reachable → stale` changes state
          cases hr0 : en0.reach with
          | reachable =>
            have hr_eq : r = (some { en0 with reach := .stale }, []) := by
              simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep]
            refine ⟨?_, ?_⟩
            · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
              rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
              · exact Or.inl h1
              · by_cases hxa : x = a
                · subst hxa; exfalso
                  simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
                  subst hcx
                  rcases hcas with ⟨h, _⟩ | ⟨h | h, _, _, _⟩ <;> cases h
                · right; left
                  simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                    hxa, ↓reduceIte] at hcx hcas
                  refine ⟨x, en', hcx, ?_⟩
                  rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨hr,
                      fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                      fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
              · simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                  List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem hlt
                by_cases hxa : x = a
                · subst hxa; simp at hmem
                · simp only [hxa, ↓reduceIte] at hlt
                  exact Or.inr (Or.inr (Or.inl ⟨x, act', hmem.1, hlt⟩))
              · right; right; right; left
                have hsol0 : sol ∈ q.nd.owedNa := by
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using hsol
                refine ⟨sol, hsol0, hany, ?_, hlt⟩
                rcases hready with hu0 | hres
                · exact Or.inl hu0
                · right
                  by_cases hxa : sol.ip.src = a
                  · subst hxa; simp [hc0, hr0]
                  · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
              · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
            · intro x act' hx
              simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
              by_cases hxa : x = a
              · subst hxa; simp at hx
              · simp only [hxa, ↓reduceIte]; exact hmatch x act' hx.1
          | incomplete | stale | delay | probe =>
            exact hfrom_same (by simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep])
        · -- `delayTimeout`: only `delay → (probe, [unicastNs])` changes state
          cases hr0 : en0.reach with
          | delay =>
            have hr_eq : r = (some { en0 with reach := .probe }, [.unicastNs]) := by
              simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep]
            refine ⟨?_, ?_⟩
            · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
              rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
              · exact Or.inl h1
              · by_cases hxa : x = a
                · subst hxa; exfalso
                  simp [n2, n1, hr_eq, hc0, hr0, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx hcas
                  subst hcx
                  simp at hcas
                · right; left
                  simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                    hxa, ↓reduceIte] at hcx hcas
                  refine ⟨x, en', hcx, ?_⟩
                  rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨hr,
                      fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                      fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
              · by_cases hxa : x = a
                · subst hxa; exfalso
                  simp [n2, n1, hr_eq, hc0, hr0, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
                  omega
                · right; right; left
                  simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                    hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
                    false_and, and_false, exists_false, or_false] at hmem hlt
                  exact ⟨x, act', hmem.1, hlt⟩
              · right; right; right; left
                have hsol0 : sol ∈ q.nd.owedNa := by
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
                refine ⟨sol, hsol0, hany, ?_, hlt⟩
                rcases hready with hu0 | hres
                · exact Or.inl hu0
                · right
                  by_cases hxa : sol.ip.src = a
                  · subst hxa; simp [hc0, hr0]
                  · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
              · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
            · intro x act' hx
              simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
              by_cases hxa : x = a
              · subst hxa; simp only [↓reduceIte]
                rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
                · cases act' <;> simp at hcond
                  exact ⟨{ en0 with reach := .probe }, rfl, Or.inr ⟨rfl, rfl⟩⟩
                · rw [List.mem_singleton] at ha1_m; subst ha1_m
                  exact ⟨{ en0 with reach := .probe }, rfl, Or.inr ⟨rfl, rfl⟩⟩
              · simp only [hxa, ↓reduceIte]
                rcases hx with ⟨hm, _⟩ | ⟨_, _, hne, _⟩
                · exact hmatch x act' hm
                · exact absurd hne.symm hxa
          | incomplete | reachable | stale | probe =>
            exact hfrom_same (by simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep])
        · -- `retransTimeout`: only `incomplete` or `probe` changes state (re-solicit or delete)
          cases hr0 : en0.reach with
          | incomplete =>
            by_cases hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxMulticastSolicit
            · have hr_eq : r = (some en0, [.multicastNs]) := by
                simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
              refine ⟨?_, ?_⟩
              · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
                rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
                · exact Or.inl h1
                · by_cases hxa : x = a
                  · subst hxa; exfalso
                    simp only [n2, ↓reduceIte] at hcas
                    have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
                    rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
                    · omega
                    · dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega
                  · right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, ↓reduceIte] at hcx hcas
                    refine ⟨x, en', hcx, ?_⟩
                    rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨hr,
                        fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                        fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
                · by_cases hxa : x = a
                  · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
                    dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
                    omega
                  · right; right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
                      false_and, and_false, exists_false, or_false] at hmem hlt
                    exact ⟨x, act', hmem.1, hlt⟩
                · right; right; right; left
                  have hsol0 : sol ∈ q.nd.owedNa := by
                    simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
                  refine ⟨sol, hsol0, hany, ?_, hlt⟩
                  rcases hready with hu0 | hres
                  · exact Or.inl hu0
                  · right
                    by_cases hxa : sol.ip.src = a
                    · subst hxa; simp [n2, n1, hr_eq, hr0, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hres
                    · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
                · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
              · intro x act' hx
                simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                  List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp only [↓reduceIte]
                  rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
                  · cases act' <;> simp [hr0] at hcond
                    exact ⟨en0, rfl, Or.inl ⟨rfl, hr0⟩⟩
                  · rw [List.mem_singleton] at ha1_m; subst ha1_m
                    exact ⟨en0, rfl, Or.inl ⟨rfl, hr0⟩⟩
                · simp only [hxa, ↓reduceIte]
                  rcases hx with ⟨hm, _⟩ | ⟨_, _, hne, _⟩
                  · exact hmatch x act' hm
                  · exact absurd hne.symm hxa
            · have hr_eq : r = (none, [.addressUnreachable]) := by
                simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
              refine ⟨?_, ?_⟩
              · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
                rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
                · exact Or.inl h1
                · by_cases hxa : x = a
                  · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
                  · right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, ↓reduceIte] at hcx hcas
                    refine ⟨x, en', hcx, ?_⟩
                    rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨hr,
                        fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                        fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
                · by_cases hxa : x = a
                  · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
                    dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
                    omega
                  · right; right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
                      false_and, and_false, exists_false, or_false] at hmem hlt
                    exact ⟨x, act', hmem.1, hlt⟩
                · right; right; right; left
                  have hsol0 : sol ∈ q.nd.owedNa := by
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, List.contains_cons, beq_self_eq_true,
                      Bool.true_or, ↓reduceIte, List.mem_filter] at hsol
                    exact hsol.1
                  refine ⟨sol, hsol0, hany, ?_, hlt⟩
                  rcases hready with hu0 | hres
                  · exact Or.inl hu0
                  · right
                    by_cases hxa : sol.ip.src = a
                    · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hres
                    · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
                · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
              · intro x act' hx
                simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                  List.mem_append, List.mem_filter, List.mem_map] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp at hx
                · simp only [hxa, ↓reduceIte]
                  rcases hx with ⟨hm, _⟩ | ⟨_, _, hne⟩
                  · exact hmatch x act' hm
                  · exact absurd (congrArg Prod.fst hne).symm hxa
          | probe =>
            by_cases hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxUnicastSolicit
            · have hr_eq : r = (some en0, [.unicastNs]) := by
                simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
              refine ⟨?_, ?_⟩
              · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
                rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
                · exact Or.inl h1
                · by_cases hxa : x = a
                  · subst hxa; exfalso
                    simp only [n2, ↓reduceIte] at hcas
                    have hmax_le := Nat.le_max_left (t + q.nd.vars.retransTimer) q.nd.retransChangedAt
                    rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩
                    · omega
                    · dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt; omega
                  · right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, ↓reduceIte] at hcx hcas
                    refine ⟨x, en', hcx, ?_⟩
                    rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨hr,
                        fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                        fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
                · by_cases hxa : x = a
                  · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
                    dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
                    omega
                  · right; right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq,
                      false_and, and_false, exists_false, or_false] at hmem hlt
                    exact ⟨x, act', hmem.1, hlt⟩
                · right; right; right; left
                  have hsol0 : sol ∈ q.nd.owedNa := by
                    simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
                  refine ⟨sol, hsol0, hany, ?_, hlt⟩
                  rcases hready with hu0 | hres
                  · exact Or.inl hu0
                  · right
                    by_cases hxa : sol.ip.src = a
                    · subst hxa; simp [hc0, hr0]
                    · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
                · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
              · intro x act' hx
                simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                  List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp only [↓reduceIte]
                  rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
                  · cases act' <;> simp [hr0] at hcond
                    exact ⟨en0, rfl, Or.inr ⟨rfl, hr0⟩⟩
                  · rw [List.mem_singleton] at ha1_m; subst ha1_m
                    exact ⟨en0, rfl, Or.inr ⟨rfl, hr0⟩⟩
                · simp only [hxa, ↓reduceIte]
                  rcases hx with ⟨hm, _⟩ | ⟨_, _, hne, _⟩
                  · exact hmatch x act' hm
                  · exact absurd hne.symm hxa
            · have hr_eq : r = (none, []) := by
                simp [r, hc0, hr0, hlt3, _root_.Link.Nd.Host.nudStep]
              refine ⟨?_, ?_⟩
              · intro hod; apply hnod; refine ⟨hod.1, ?_⟩
                rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
                · exact Or.inl h1
                · by_cases hxa : x = a
                  · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hcx
                  · right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, ↓reduceIte] at hcx hcas
                    refine ⟨x, en', hcx, ?_⟩
                    rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨hr,
                        fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)),
                        fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)), hlt⟩
                · by_cases hxa : x = a
                  · subst hxa; exfalso; simp only [n2, ↓reduceIte] at hlt
                    dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hlt
                    omega
                  · right; right; left
                    simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                      hxa, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem hlt
                    exact ⟨x, act', hmem.1, hlt⟩
                · right; right; right; left
                  have hsol0 : sol ∈ q.nd.owedNa := by
                    simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using hsol
                  refine ⟨sol, hsol0, hany, ?_, hlt⟩
                  rcases hready with hu0 | hres
                  · exact Or.inl hu0
                  · right
                    by_cases hxa : sol.ip.src = a
                    · subst hxa; simp [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hres
                    · simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxa] using hres
                · obtain ⟨a5, d5, h5a, h5b⟩ := h5
                  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a5, d5, ?_, h5b⟩)))
                  simpa [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, List.contains_nil] using h5a
              · intro x act' hx
                simp only [n2, n1, hr_eq, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                  List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
                by_cases hxa : x = a
                · subst hxa; simp at hx
                · simp only [hxa, ↓reduceIte]; exact hmatch x act' hx.1
          | reachable | stale | delay =>
            exact hfrom_same (by simp [r, hc0, hr0, _root_.Link.Nd.Host.nudStep])
    exact ⟨hm_false m hm, hnud_both.1, by cases ev <;> exact hnd_own, hnud_both.2⟩
  | resolve t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, -, hca, -, -, -, m, hm, rfl⟩ := hstep
    have hmatch' : OwedNsMatchesCache ({ (q.nd.setEntry t a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).1 false).act a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).2 with missedDeadline := m }) := by
      intro x act' hx
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Nd.Host.nudStep, List.mem_append, List.mem_filter, List.mem_map, Prod.mk.injEq] at hx ⊢
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte]
        rcases hx with ⟨_, hcond⟩ | ⟨a1, ⟨ha1_m, _⟩, -, rfl⟩
        · cases act' <;> simp at hcond
          exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rw [List.mem_singleton] at ha1_m; subst ha1_m
          exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [hxa, ↓reduceIte]
        rcases hx with ⟨hm', _⟩ | ⟨_, _, hne, _⟩
        · exact hmatch x act' hm'
        · exact absurd hne.symm hxa
    refine ⟨hm_false m hm, ?_, hnd_own, hmatch'⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · exact Or.inl h1
    · by_cases hxa : x = a
      · subst hxa; exfalso
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep] at hcx hcas
        subst hcx
        simp at hcas
      · right; left
        simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, hxa, ↓reduceIte] at hcx hcas
        refine ⟨x, en', hcx, ?_⟩
        rcases hcas with h | ⟨hr, hnm', hnu', hlt⟩
        · exact Or.inl h
        · refine Or.inr ⟨hr, fun h => hnm' ?_, fun h => hnu' ?_, hlt⟩
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxa]⟩)
    · by_cases hxa : x = a
      · subst hxa; exfalso
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, hca] at hlt
        omega
      · right; right; left
        simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, hxa, Ne.symm hxa, ↓reduceIte, List.mem_append, List.mem_filter,
          List.mem_map, Prod.mk.injEq, false_and, and_false, exists_false, or_false] at hmem hlt
        exact ⟨x, act', hmem.1, hlt⟩
    · right; right; right; left
      refine ⟨sol, hsol, hany, ?_, hlt⟩
      rcases hready with hu0 | hres
      · exact Or.inl hu0
      · right
        by_cases hxa : sol.ip.src = a
        · subst hxa
          simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            _root_.Link.Nd.Host.nudStep] at hres
        · simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            _root_.Link.Nd.Host.nudStep, hxa] using hres
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | age t0 own' reports =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, ⟨hown', -⟩, m, hm, rfl⟩ := hstep
    have hage_addr : ∀ o o', (_root_.Link.Nd.Host.age t o).1 = some o' →
        o'.address = o.address ∧ o'.anycast = o.anycast ∧
        (∀ d, o'.status = .tentative d → o.status = .tentative d) := by
      intro o o' ho'
      unfold _root_.Link.Nd.Host.age at ho'
      cases hs : _root_.Link.Nd.Host.addressState t o.validUntil o.preferredUntil <;>
        cases hst : o.status with
        | tentative _ =>
          simp only [hs, hst, Prod.fst, Option.some.injEq, reduceCtorEq] at ho'
          try (cases ho'; exact ⟨rfl, rfl, fun _ h => by simp [hst] at h ⊢; exact h⟩)
        | assigned dep =>
          cases dep <;> simp only [hs, hst, Prod.fst, Option.some.injEq, reduceCtorEq] at ho'
          all_goals cases ho'
          all_goals exact ⟨rfl, rfl, fun _ h => by first | cases h | (rw [hst] at h; cases h)⟩
    have hnd_own' : (own'.map (·.address)).Nodup := by
      rw [hown']
      have hgen : ∀ (os : List _root_.Link.Nd.Host.OwnAddress), (os.map (·.address)).Nodup →
          ((os.filterMap fun o => (_root_.Link.Nd.Host.age t o).1).map (·.address)).Nodup := by
        intro os hos
        induction os with
        | nil => simp
        | cons o os ih =>
          simp only [List.map_cons, List.nodup_cons] at hos
          have ih' := ih hos.2
          simp only [List.filterMap_cons]
          cases ha : (_root_.Link.Nd.Host.age t o).1 with
          | none => exact ih'
          | some o' =>
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih'⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨y, hy, hy_addr⟩ := hmem
            rw [List.mem_filterMap] at hy
            obtain ⟨x, hx, hfx⟩ := hy
            have h1 := (hage_addr o o' ha).1
            have h2 := (hage_addr x y hfx).1
            apply hos.1
            rw [List.mem_map]
            exact ⟨x, hx, by rw [← h2, hy_addr, h1]⟩
      exact hgen q.nd.own hnd_own
    refine ⟨hm_false m hm, ?_, hnd_own', hmatch⟩
    intro hod; apply hnod; refine ⟨hod.1, ?_⟩
    rcases hod.2 with ⟨x, d, htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
    · left
      have htx0 : q.nd.test x = some d := by
        unfold _root_.Link.Calls.NdState.test at htx ⊢
        rw [hown'] at htx
        have hgen : ∀ (os : List _root_.Link.Nd.Host.OwnAddress),
            (os.filterMap fun o => (_root_.Link.Nd.Host.age t o).1).findSome?
              (fun o => if o.address = x then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
            (os.map (·.address)).Nodup →
            os.findSome? (fun o => if o.address = x then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d := by
          intro os htx' hos
          induction os with
          | nil => simp at htx'
          | cons o os ih =>
            simp only [List.map_cons, List.nodup_cons] at hos
            simp only [List.filterMap_cons] at htx'
            cases ha : (_root_.Link.Nd.Host.age t o).1 with
            | none =>
              rw [ha] at htx'
              have hrec := ih htx' hos.2
              simp only [List.findSome?_cons]
              by_cases hoa : o.address = x
              · exfalso
                rw [List.findSome?_eq_some_iff] at hrec
                obtain ⟨_, o2, _, hos', ho2, -⟩ := hrec
                have h2 : o2.address = x := by split at ho2; assumption; cases ho2
                apply hos.1; rw [List.mem_map]
                exact ⟨o2, by rw [hos']; simp, h2.trans hoa.symm⟩
              · simp [hoa, hrec]
            | some o' =>
              rw [ha] at htx'
              obtain ⟨h1, -, h3⟩ := hage_addr o o' ha
              simp only [List.findSome?_cons] at htx' ⊢
              by_cases hoa : o.address = x
              · rw [h1] at htx'; simp only [hoa, ↓reduceIte] at htx' ⊢
                cases hst' : o'.status with
                | tentative d' =>
                  rw [hst'] at htx'; cases htx'
                  rw [h3 d hst']
                | assigned _ =>
                  rw [hst'] at htx'
                  exfalso
                  have hrec := ih htx' hos.2
                  rw [List.findSome?_eq_some_iff] at hrec
                  obtain ⟨_, o2, _, hos', ho2, -⟩ := hrec
                  have h2 : o2.address = x := by split at ho2; assumption; cases ho2
                  apply hos.1; rw [List.mem_map]
                  exact ⟨o2, by rw [hos']; simp, h2.trans hoa.symm⟩
              · rw [h1] at htx'; simp only [hoa, ↓reduceIte] at htx' ⊢
                exact ih htx' hos.2
        exact hgen q.nd.own htx hnd_own
      exact ⟨x, d, htx0, hcas⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right; left
      have hsol0 : sol ∈ q.nd.owedNa := (List.mem_filter.mp hsol).1
      have hany0 : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
        rw [hown', List.any_eq_true] at hany
        obtain ⟨o', ho', hp⟩ := hany
        rw [List.mem_filterMap] at ho'
        obtain ⟨o, ho, hfo⟩ := ho'
        obtain ⟨h1, h2, -⟩ := hage_addr o o' hfo
        rw [List.any_eq_true]
        exact ⟨o, ho, by simpa [h1, h2] using hp⟩
      exact ⟨sol, hsol0, hany0, hready, hlt⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | ipv6DisabledDrop _ _ | nd _ _ _ _ _ _ _ | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ | bareIpIn _ _ =>
    cases hb
  | send6 _ _ _ _ _ | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ =>
    cases ha
  | up _ =>
    cases hu
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | bareIpOut _ =>
    cases hd

/-- Multi-step lift of `silentAt_step_preserves_not_overdue`. -/
theorem silentAt_runs_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hnd_own, hmatch⟩
  | snoc _ hstep ih =>
    obtain ⟨hnm1, hnod1, hnd1, hm1⟩ := ih (fun e he => hsil e (List.mem_append_left _ he))
    exact silentAt_step_preserves_not_overdue hstep
      (hsil _ (List.mem_append_right _ (List.mem_singleton_self _))) hnm1 hnod1 hnd1 hm1

/-- Helper for `send6_preserves_not_overdue`: applying `nudStep (some en) (.send en.isRouter)` to a
state `q1` preserves `missedDeadline = false ∧ ¬ Overdue ∧ Nodup ∧ OwedNsMatchesCache`. -/
private theorem send6_nud_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q1 : _root_.Link.Calls.State} {hop : _root_.Link.Nd.Ip6} {en : _root_.Link.Nd.Host.Entry}
    (hc : q1.nd.cache hop = some en) (hne_inc : en.reach ≠ .incomplete)
    (hq1_nm : q1.nd.missedDeadline = false) (hq1_nod : ¬ q1.nd.Overdue c t)
    (hq1_own : (q1.nd.own.map (·.address)).Nodup) (hq1_match : OwedNsMatchesCache q1.nd) :
    let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
    let nd' := (q1.nd.setEntry t hop ns.1 false).act hop ns.2
    nd'.missedDeadline = false ∧ ¬ nd'.Overdue c t ∧
      (nd'.own.map (·.address)).Nodup ∧ OwedNsMatchesCache nd' := by
  dsimp only
  cases hr : en.reach with
  | incomplete => exact absurd hr hne_inc
  | stale =>
    have hnud : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) =
        (some { en with reach := .delay }, []) := by simp [_root_.Link.Nd.Host.nudStep, hr]
    rw [hnud]
    refine ⟨hq1_nm, ?_, hq1_own, ?_⟩
    · intro hod; apply hq1_nod; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · exact Or.inl h1
      · by_cases hxh : x = hop
        · subst hxh; exfalso
          simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr] at hcx hcas
          subst hcx
          omega
        · right; left
          simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxh, ↓reduceIte] at hcx hcas
          refine ⟨x, en', hcx, ?_⟩
          rcases hcas with h | ⟨hr', hnm', hnu', hlt⟩
          · exact Or.inl h
          · exact Or.inr ⟨hr',
              fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxh]⟩)),
              fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxh]⟩)), hlt⟩
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem hlt
        by_cases hxh : x = hop
        · subst hxh; simp at hmem
        · simp only [hxh, ↓reduceIte] at hlt
          exact Or.inr (Or.inr (Or.inl ⟨x, act', hmem.1, hlt⟩))
      · right; right; right; left
        have hsol0 : sol ∈ q1.nd.owedNa := by
          simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
        refine ⟨sol, hsol0, hany, ?_, hlt⟩
        rcases hready with hu0 | hres
        · exact Or.inl hu0
        · right
          by_cases hxh : sol.ip.src = hop
          · subst hxh; simp [hc, hr]
          · simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxh] using hres
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · intro x act' hx
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
      by_cases hxh : x = hop
      · subst hxh; simp at hx
      · simp only [hxh, ↓reduceIte]; exact hq1_match x act' hx.1
  | reachable | delay | probe =>
    have hnud : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) = (some en, []) := by
      simp [_root_.Link.Nd.Host.nudStep, hr]
    have hnd_eq : (q1.nd.setEntry t hop (some en) false).act hop [] = q1.nd := by
      have hns_f : (q1.nd.owedNs.filter fun p =>
          if p.1 = hop then (p.2 == .multicastNs && (en.reach == .incomplete)) ||
            (p.2 == .unicastNs && (en.reach == .probe)) else true) = q1.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro ⟨x, act'⟩ hm'
        by_cases hxh : x = hop
        · subst hxh
          obtain ⟨en1, hce1, hcas⟩ := hq1_match x act' hm'
          rw [hc] at hce1; cases hce1
          rcases hcas with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;> simp [hr1]
        · simp [hxh]
      cases hq1nd : q1.nd
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Calls.pushOwedUp_nil,
        List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
      rw [hq1nd] at hc hns_f
      dsimp only at hc hns_f
      simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.or_false, Bool.false_eq_true, and_false, ↓reduceIte]
      congr 1
      funext x; by_cases hxh : x = hop <;> simp [hxh, hc]
    rw [hnud]; dsimp only; rw [hnd_eq]
    exact ⟨hq1_nm, hq1_nod, hq1_own, hq1_match⟩

/-- `Step.send6` at time `t` preserves `missedDeadline = false ∧ ¬ Overdue c t ∧ Nodup ∧ OwedNsMatchesCache`. -/
theorem send6_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q (.send6 t f hop r w) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  obtain ⟨-, -, -, -, -, -, -, -, m, hm, hrest⟩ := hstep
  have hm_f : m = false := by
    cases hmv : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hmv with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod h2
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true =>
    simp only [hmc, Bool.true_or, ↓reduceIte] at hrest; subst hrest
    exact ⟨hm_f, hnod, hnd_own, hmatch⟩
  | false =>
    simp only [hmc, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨en, m', hc, hne_inc, -, -, hq'⟩ := hrest
    cases hdu : (_root_.Link.Nd.isMulticast (_root_.Link.Nd.ip6At f.bytes 24) ||
        _root_.Link.Nd.isUnspecified (_root_.Link.Nd.ip6At f.bytes 24)) with
    | true =>
      simp only [hdu, ↓reduceIte] at hq'
      subst hq'
      exact send6_nud_preserves (q1 := { q.at t with nd := { q.nd with missedDeadline := m } })
        hc hne_inc hm_f hnod hnd_own hmatch
    | false =>
      simp only [hdu, Bool.false_eq_true, ↓reduceIte] at hq'
      subst hq'
      exact send6_nud_preserves
        (q1 := { q.at t with nd := { q.nd with dest := q.nd.dest.sent (_root_.Link.Nd.ip6At f.bytes 24) hop, missedDeadline := m } })
        hc hne_inc hm_f hnod hnd_own hmatch

/-- Under `StateInv c s q` and `SolicitAtInv s`, if `s.now < s.due` then `nd_ready_len s s.now = 0`. -/
theorem nd_ready_len_zero_of_lt_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hlt : s.now.val < s.due.val) :
    ∀ len, discovery.Link.nd_ready_len Mem s s.now = ok len → len.val = 0 := by
  intro len hlen
  obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl, -, -, -, -, -, hiff0⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  rw [hlen, ok.injEq] at hrl; subst hrl
  apply hiff0.mpr
  refine ⟨?_, ?_, ?_⟩
  · -- `dad.val = s.nd.own_len.val`
    obtain ⟨dad', hdad', hdad_le, hdad_found, -⟩ :=
      LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
    rw [hdad, ok.injEq] at hdad'; subst hdad'
    by_contra hne
    have hlt_d : dad.val < s.nd.own_len.val := by omega
    obtain ⟨o, ho, htent, hlt_tr, -, hpass⟩ := hdad_found hlt_d
    have hdb := inv.due_bound.2.1 dad.val hlt_d o ho htent
    have hdad1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    have hs0 : o.dad.sent.val = 0 := by omega
    obtain ⟨-, -, hst_le, hsent0, -⟩ := inv.own_dad_inv dad.val hlt_d o ho htent
    obtain ⟨-, hdl⟩ := hsent0 hs0
    have hra : ownRetryAt o s.nd.retrans_ms ≤ s.now.val := by
      unfold ownRetryAt
      cases hr : o.refused with
      | Never => exact Nat.zero_le _
      | At t => exact hpass t hr
    have hact : activeAt (max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms)) ≤
        max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms) := Nat.min_le_left _ _
    omega
  · -- `ns.val = 8`
    obtain ⟨ns', src', -, hns', hns_le, hns_found, -⟩ :=
      LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
    rw [hns, ok.injEq] at hns'; subst hns'
    by_contra hne
    have hlt_n : ns.val < 8 := by omega
    obtain ⟨-, n, hn, hnz, hwn, hsp⟩ := hns_found hlt_n
    have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
    have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
    have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ s.now.val := by
      cases hwm : n.ns_spaced_from with
      | Never => simp [whenReady]
      | At t0 =>
        rw [hwm] at hsp
        simp only [whenReady]; omega
    have hact : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) ≤
        whenReady n.ns_spaced_from s.nd.retrans_ms.val := Nat.min_le_left _ _
    omega
  · -- `rs = false`
    obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
    rw [hrs, ok.injEq] at hrs'; subst hrs'
    cases hrsv : rs with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hsa_ne, -, hcas⟩ := hrs_iff.mp hrsv
      have hdb := inv.due_bound.1
      rcases hsol hsa_ne with ⟨hs0, hsa_eq⟩ | ⟨hpos, -, l, hl_eq, hsa_eq⟩
      · rcases hcas with ⟨-, hle_d, -⟩ | ⟨hne0, -⟩
        · have hact : activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val) ≤
              s.nd.enabled_at.val + s.nd.rs_delay.val := Nat.min_le_left _ _
          omega
        · exact hne0 hs0
      · rcases hcas with ⟨hs0, -⟩ | ⟨-, hlr⟩
        · have : s.nd.solicitations.val = 0 := by rw [hs0]; rfl
          omega
        · rw [hl_eq] at hlr
          have hact : activeAt (l.val + 4000) ≤ l.val + 4000 := Nat.min_le_left _ _
          omega

/-- `StateInv.flush_expired` preserves `CleanAt` and does not modify `s`. -/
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
        (q0.nd.missedDeadline = false → ¬ q0.nd.Overdue c q0.arp.clock → q'.nd = q0.nd) := by
    intro n
    induction n with
    | zero =>
      intro q0 inv0 hlen
      have hemp : q0.arp.table = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact ⟨[], q0, .nil rfl, by simp, rfl, inv0, by simp [hemp], fun _ _ => rfl⟩
    | succ k ih =>
      intro q0 inv0 hlen
      by_cases hall : ∀ ea ∈ q0.arp.table, q0.arp.clock < ea.2 + c.station.timeout
      · exact ⟨[], q0, .nil rfl, by simp, rfl, inv0, hall, fun _ _ => rfl⟩
      · have hex : ∃ ea ∈ q0.arp.table, ea.2 + c.station.timeout ≤ q0.arp.clock := by
          by_contra hno; apply hall; intro ea hea; by_contra hle; exact hno ⟨ea, hea, by omega⟩
        obtain ⟨⟨e, a⟩, hmem, hexp⟩ := hex
        obtain ⟨m, hstep, inv1⟩ := inv0.flush_one e a hmem hexp
        have hlen1 : (q0.arp.table.erase (e, a)).length ≤ k := by
          have := List.length_erase_of_mem hmem; omega
        let q1 : _root_.Link.Calls.State :=
          { q0 with arp := { q0.arp with table := q0.arp.table.erase (e, a) },
                    nd := { q0.nd with missedDeadline := m } }
        obtain ⟨es, q', hruns, hsil, hclk, inv', hfresh, hnd_eq⟩ := ih q1 inv1 hlen1
        refine ⟨.station (.flush q0.arp.clock e a) :: es, q', ?_, ?_, hclk, inv', hfresh, ?_⟩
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
  obtain ⟨es, q', hruns, hsil, hclk, inv', hfresh, hnd_eq⟩ :=
    haux q.arp.table.length q inv (le_refl _)
  refine ⟨es, q', hruns, hsil, hclk, inv', hfresh, fun t hle hclean => ?_⟩
  have hnod0 : ¬ q.nd.Overdue c q.arp.clock := by
    intro hod
    apply hclean.2.1
    refine ⟨hod.1, ?_⟩
    rcases hod.2 with ⟨a, d, h1, h2⟩ | ⟨a, en, h1, h2⟩ | ⟨a, act, h1, h2⟩ | ⟨sol, h1, h2, h3, h4⟩ | ⟨a, d, h1, h2⟩
    · left; refine ⟨a, d, h1, ?_⟩
      rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨x, Nat.lt_of_lt_of_le y hle⟩
      · exact Or.inr ⟨x, Nat.lt_of_lt_of_le y hle⟩
    · right; left; refine ⟨a, en, h1, ?_⟩
      rcases h2 with ⟨x, y⟩ | ⟨x, y1, y2, y3⟩
      · exact Or.inl ⟨x, Nat.lt_of_lt_of_le y hle⟩
      · exact Or.inr ⟨x, y1, y2, Nat.lt_of_lt_of_le y3 hle⟩
    · right; right; left; exact ⟨a, act, h1, Nat.lt_of_lt_of_le h2 hle⟩
    · right; right; right; left; exact ⟨sol, h1, h2, h3, Nat.lt_of_lt_of_le h4 hle⟩
    · right; right; right; right; exact ⟨a, d, h1, Nat.lt_of_lt_of_le h2 hle⟩
  have hnd := hnd_eq hclean.1 hnod0
  exact cleanAt_of_nd_eq hclean (le_of_eq hclk.symm)
    (by rw [hnd]; exact nd_with_missed_false hclean.1)
    (by rw [hnd]; exact hclean.1) rfl rfl

/-- `Link.write_request` preserves `StateInv`, `s.nd`, and `CleanAt` (using `flush_expired_clean`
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
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      s'.nd = s.nd ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      FramesNotDad c es := by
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
  have hnot_cached : ∀ m ∈ s.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
      m.address ≠ n0.address := by
    intro m hm hmk _ haddr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    by_cases hji : j = idx.val
    · subst hji
      have hmj : s.neighbours.val[idx.val] = n0 := by
        rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
      rw [hmj, hku] at hmk; cases hmk
    · exact inv.nb_nodup j idx.val hj8 hidx_lt hji _ _ (List.getElem?_eq_getElem hj) hn_get
        (by rw [hmk]; intro hc; cases hc) (by rw [hku]; intro hc; cases hc) haddr
  have hover : ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val := by
    intro u hu; rw [hu] at hunh; exact hunh
  obtain ⟨es0, q0, hruns0, hsil0, hclk0, inv0, hfresh0, hclean0⟩ := flush_expired_clean inv
  obtain ⟨esU, q1, hrunsU, hsilU, hclkU, -, hndU, inv1, hfresh1, hnone⟩ :=
    inv0.forget_unkept n0.address hover hnot_cached hfresh0
  let es1 := es0 ++ esU
  have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
    runs_append hruns0 hrunsU
  have hclk1 : q1.arp.clock = q.arp.clock := by rw [hclkU, hclk0]
  have hsil1 : ∀ e ∈ es1,
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some q.arp.clock) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsil0 e h; exact ⟨h1, h2, h3, h4, Or.inr h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsilU e h; exact ⟨h1, h2, h3, h4, Or.inl h5⟩
  have hclean1 : ∀ t, q.arp.clock ≤ t → CleanAt c s q t → CleanAt c s q1 t := by
    intro t hle hcl
    have hcl0 := hclean0 t hle hcl
    exact cleanAt_of_nd_eq hcl0 (le_of_eq hclkU.symm)
      (by rw [hndU]; exact nd_with_missed_false hcl0.1) (by rw [hndU]; exact hcl0.1) rfl rfl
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
    rintro ⟨e, he, -, hspa⟩
    obtain ⟨ea, hea_mem, rfl⟩ := List.mem_map.mp he
    exact hnone ea hea_mem hspa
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
    · refine ⟨by rw [macOf_toList, hst_hw], rfl, hbc, rfl⟩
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
      Or.inl heth_req, hsp_app, rfl⟩, hm, rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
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
  refine ⟨s', out', es1 ++ [ev_req], q', hrun, hout'_len, .snoc hruns1 hstep_req, ?_, ?_, ?_, ?_, ?_, hinv', ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.1)]; rfl
  · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsil1 e he).2.2.2.1)]; rfl
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rcases (hsil1 e h1).2.2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, inv.clock_eq])
    · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr rfl
  · rfl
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
  · intro e he hdown t a opts ip icmp r w heq
    rcases List.mem_append.mp he with h1 | h2
    · exact hdown (hsil1 e h1).2.2.2.1
    · simp only [List.mem_singleton] at h2
      subst h2
      simp [ev_req] at heq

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
  exact ⟨q.arp, q.nd.missedDeadline, rfl, rfl, by cases q; rfl, (fun _ _ _ h => by cases h), Or.inl rfl⟩

private theorem scratch_slice_ok (n : Usize) (hle : n.val ≤ 96) :
    ∃ (s1 : Slice U8) (back : Slice U8 → Std.Array U8 96#usize),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := n } = ok (s1, back) ∧
      s1.length = n.val := by
  unfold core.array.Array.index_mut
  have hlen : n.val ≤ (Array.repeat 96#usize 0#u8).to_slice.length := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]; exact hle
  obtain ⟨⟨s1, b⟩, hs1, -, hs1_len, -⟩ := LinkStationSend.ok_of_spec (show
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 96#usize 0#u8).to_slice { «end» := n } ⦃ p =>
        p.1.val = (Array.repeat 96#usize 0#u8).to_slice.val.slice 0 n.val ∧ p.1.length = n.val ∧
        ∀ s', (p.2 s').val = (Array.repeat 96#usize 0#u8).to_slice.val.setSlice! 0 s'.val ⦄ by
    step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
  exact ⟨s1, fun o => (Array.repeat 96#usize 0#u8).from_slice (b o), by simp [core.ops.index.IndexMutSlice, hs1], hs1_len⟩

private theorem ownRefused_of_step {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hnd : ∀ t a opts ip icmp r w0, e ≠ .dadNs t a opts ip icmp r w0)
    (hb : (_root_.Link.Calls.rfc c).below e = [])
    (ha : (_root_.Link.Calls.rfc c).above e = [])
    (hu : (_root_.Link.Calls.rfc c).up e = [])
    (hd : (_root_.Link.Calls.rfc c).down e = [.frame w])
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ d : _root_.Link.Calls.OwnRefused,
      _root_.Link.Calls.Step c q (.deviceRefusedOwn (readSendRefusal f) d) q' ∧
      (_root_.Link.Calls.rfc c).below (.deviceRefusedOwn (readSendRefusal f) d) =
        [.deviceRefused (readSendRefusal f)] ∧
      (_root_.Link.Calls.rfc c).above (.deviceRefusedOwn (readSendRefusal f) d) = [] ∧
      (_root_.Link.Calls.rfc c).up (.deviceRefusedOwn (readSendRefusal f) d) = [] ∧
      (_root_.Link.Calls.rfc c).down (.deviceRefusedOwn (readSendRefusal f) d) = [.deviceRequest] ∧
      (_root_.Link.Calls.rfc c).time (.deviceRefusedOwn (readSendRefusal f) d) =
        (_root_.Link.Calls.rfc c).time e := by
  cases e with
  | station se =>
    cases se with
    | reply r w0 =>
      obtain ⟨arp', m, hst, hm, hq', -, hb⟩ := hstep
      exact ⟨.reply r w0, ⟨arp', m, hst, hm, hq', hb.resolve_left (by intro h; cases h)⟩, rfl, rfl, rfl, rfl, rfl⟩
    | request t target req r w0 =>
      obtain ⟨arp', m, hst, hm, hq', -, hb⟩ := hstep
      exact ⟨.request t target req r w0, ⟨arp', m, hst, hm, hq', hb.resolve_left (by intro h; cases h)⟩, rfl, rfl, rfl, rfl, rfl⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _
    | send _ _ | flush _ _ _ | taken | holdBack | forget _ _ =>
      simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at ha hd
  | na t s reply opts ip icmp r w0 =>
    exact ⟨.na t s reply opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | ns t target act opts ip icmp r w0 =>
    exact ⟨.ns t target act opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | dadNs t a opts ip icmp r w0 => exact absurd rfl (hnd t a opts ip icmp r w0)
  | rs t opts ip icmp r w0 =>
    exact ⟨.rs t opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | ipv6DisabledDrop _ _ | tick _ | nd _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | nsUnsendable _ _ _ | dadEnd _ _ | nud _ _ _
  | resolve _ _ | send6 _ _ _ _ _ | collect _ _ | collectDest _ | collectRouter _ _
  | routerExpires _ _ | age _ _ _ | address4 _ | request _ _ _ _ | confirm _ _
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _
  | deviceRefusedOwn _ _ | up _ | bareIpIn _ _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha hd

/-- A Duplicate Address Detection solicitation the reading allows at `s.now`
is one `ready_dad` finds. -/
theorem dad_ready_of_step {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q q' : _root_.Link.Calls.State} (inv : StateInv c s q)
    {a : _root_.Link.Nd.Ip6} {opts ip icmp r w}
    (hstep : _root_.Link.Calls.Step c q (.dadNs s.now.val a opts ip icmp r w) q') :
    ∃ dad, discovery.Link.ready_dad Mem s s.now = ok dad ∧ dad.val < s.nd.own_len.val := by
  obtain ⟨-, -, -, d, htest, hlt_tr, hdue, -⟩ := hstep
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  unfold _root_.Link.Calls.NdState.test at htest
  rw [List.findSome?_eq_some_iff] at htest
  obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
  have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
  rw [inv.own_eq, List.mem_filterMap] at hox_mem
  obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
  obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_le := inv.own_len_le
    have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
    have hi2 : i < s.nd.own.val.length := by omega
    refine ⟨i, hi1, ?_⟩
    rw [List.getElem?_eq_getElem hi2]
    rw [List.getElem_take] at hget
    exact congrArg some hget
  obtain ⟨dad, hdad, hdad_le, -, hprev⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  refine ⟨dad, hdad, ?_⟩
  by_contra hge
  cases hst : o.state with
  | Tentative =>
    simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
    simp only at hox
    split at hox
    · rename_i haeq
      simp only [Option.some.injEq] at hox; subst hox
      have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt_tr; omega
      obtain ⟨hdt, -⟩ := (inv.own_dad_inv i hi_len o ho_get hst).2.2.2.1 hs0
      rw [← haeq, hdt, inv.dadRetryAt_eq hi_len ho_get hst] at hdue
      simp only [List.getLast?_nil] at hdue
      apply hprev i (by omega) o ho_get
      have h1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
      refine ⟨hst, by omega, Or.inl hs0, fun t ht => ?_⟩
      have hle := le_trans (le_max_right _ _) hdue
      simp only [ownRetryAt, ht] at hle
      exact hle
    · cases hox
  | Assigned =>
    simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
    simp only at hox; split at hox <;> cases hox
  | Duplicate => simp [hst] at ho_eq

/-- `unsent` of a ready Duplicate Address Detection solicitation the layer
below refused: the reading's refused `dadNs`, which counts nothing. -/
theorem dad_unsent_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (now : U64) (hnow : now.val ≤ s.now.val)
    (hready : discovery.Link.ready_owed_offset Mem s = ok s.owed_len)
    (dad : Usize) (hdad : discovery.Link.ready_dad Mem s s.now = ok dad)
    (hlt : dad.val < s.nd.own_len.val) (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ s_u es_u q_u,
      linkLayer.unsent s now f = ok s_u ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_u q_u ∧
      es_u.flatMap (_root_.Link.Calls.rfc c).below = [.deviceRefused (readSendRefusal f)] ∧
      es_u.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es_u.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es_u.flatMap (_root_.Link.Calls.rfc c).down = [.deviceRequest] ∧
      (∀ e ∈ es_u, (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s_u q_u ∧ SolicitAtInv s_u ∧
      q_u.arp.clock = s.now.val ∧
      (CleanAt c s q s.now.val → CleanAt c s_u q_u s.now.val) := by
  have hadv : fictionet_layer_link.Link.advance Mem s now = ok s := by
    rw [advance_spec]
    have hnot : ¬ (now > s.now) := by intro h; have : s.now.val < now.val := h; omega
    simp only [hnot, ↓reduceIte]
  obtain ⟨dad', hdad', -, hfound, -⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  rw [hdad, ok.injEq] at hdad'; subst hdad'
  obtain ⟨o, ho, hst, hsent, -, hpass⟩ := hfound hlt
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s', hrun, hstep_own, inv', hs', -⟩ :=
    LinkLayerNdWire.dad_refused_spec inv dad hlt o ho hst hsent hpass m hm
  have hun : linkLayer.unsent s now f = ok s' := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now f = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
    have hlt' : dad < s.nd.own_len := hlt
    rw [hadv, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true rfl), hdad, Std.bind_ok,
      ite_eq_left_of_eq_true _ _ (eq_true hlt')]
    exact hrun
  let ev : _root_.Link.Calls.Ev :=
    .deviceRefusedOwn (readSendRefusal f) (.dadNs s.now.val (ip6Of o.address))
  let q_u : _root_.Link.Calls.State :=
    { q with nd := { q.nd with
        dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q ev q_u := hstep_own
  have hRA : q_u.nd.dadRetryAt (ip6Of o.address) = s.now.val + s.nd.retrans_ms.val := by
    simp only [q_u, _root_.Link.Calls.NdState.dadRetryAt, eq_self_iff_true, ite_true]
    rw [inv.vars_eq]
  refine ⟨s', [ev], q_u, hun, runs_single hstep, by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by intro e he; simp only [List.mem_singleton] at he; subst he; rfl,
    inv', solicitAtInv_of_rsFields (by rw [hs']; rfl) hsol, inv.clock_eq, ?_⟩
  rintro ⟨hmd, hnod, live, hperm, hlive⟩
  have hm_f : m = false := by
    cases hmb : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hmb with h1 | h2
      · rw [hmd] at h1; cases h1
      · exact hnod h2
  have hs0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
  have htest_o := LinkLayerNdWire.test_of_own_at inv dad hlt o ho hst
  refine ⟨hm_f, ?_, live, hperm, ?_⟩
  · rintro ⟨hen, ⟨b, d, htb, hcas⟩ | h2 | h3 | h4 | h5⟩
    · by_cases hba : b = ip6Of o.address
      · subst hba
        have htb' : q.nd.test (ip6Of o.address) = some d := htb
        rw [htest_o] at htb'; cases htb'
        rcases hcas with ⟨-, hlt2⟩ | ⟨heq1, -⟩
        · rw [hRA] at hlt2
          have := max3_mid_add_lt hlt2
          omega
        · have h1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
          rw [inv.transmits_eq] at heq1; dsimp only at heq1; omega
      · apply hnod
        refine ⟨hen, Or.inl ⟨b, d, htb, ?_⟩⟩
        simpa only [q_u, _root_.Link.Calls.NdState.dadRetryAt, hba, ↓reduceIte] using hcas
    · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rw [hs']; exact hlive

/-- A refusal of the ready Duplicate Address Detection solicitation leaves
`linkBurst` as it was and lowers `dadRetryRank`. -/
theorem dad_refused_burst {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hpass : LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o) {s' : ArrayLink}
    (hrun : discovery.Link.dad_refused Mem s s.now idx = ok s') :
    LinkLayerWakeProgress.linkBurst s' = LinkLayerWakeProgress.linkBurst s ∧
      LinkLayerWakeProgress.dadRetryRank s' < LinkLayerWakeProgress.dadRetryRank s := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s1, hrun1, -, -, hs1, dl, hown1⟩ :=
    LinkLayerNdWire.dad_refused_spec inv idx hidx o ho hst hsent hpass m hm
  rw [hrun1, ok.injEq] at hrun; subst hrun
  have hsent0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hle4 := inv.own_len_le
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen1 : s1.nd.own_len = s.nd.own_len := by rw [hs1]
  let o' : nd.Own := { o with deadline := dl, refused := .At s.now }
  have htake : s1.nd.own.val.take s1.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    rw [hlen1, hown1, List.take_set]
  have hti : idx.val < (s.nd.own.val.take s.nd.own_len.val).length := by
    rw [List.length_take]; omega
  have hL : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'hti = o :=
    Option.some.inj ((List.getElem?_eq_getElem hti).symm.trans
      (by rw [List.getElem?_take_of_lt hidx]; exact ho))
  have hcnt : ∀ p : nd.Own → Bool, p o' = p o →
      (s1.nd.own.val.take s1.nd.own_len.val).countP p =
        (s.nd.own.val.take s.nd.own_len.val).countP p := by
    intro p hp
    have h := LinkLayerNdCore.countP_set p (s.nd.own.val.take s.nd.own_len.val) idx.val o' hti
    rw [hL, hp] at h
    rw [htake]; omega
  refine ⟨?_, ?_⟩
  · have hT := hcnt LinkLayerWakeProgress.isTentative rfl
    have hdu : LinkLayerWakeProgress.dadUnsentCount s1 = LinkLayerWakeProgress.dadUnsentCount s := by
      unfold LinkLayerWakeProgress.dadUnsentCount; exact hcnt _ rfl
    have hcore : LinkLayerWakeProgress.coreWakeRank s1 = LinkLayerWakeProgress.coreWakeRank s := by
      unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount
        LinkLayerWakeProgress.knownNdCount
      rw [hT]; rw [hs1]
    have hrs : LinkLayerWakeProgress.rsBurst s1 = LinkLayerWakeProgress.rsBurst s := by
      unfold LinkLayerWakeProgress.rsBurst; rw [hs1]
    have harp : LinkLayerWakeProgress.arpBurst s1 = LinkLayerWakeProgress.arpBurst s := by
      unfold LinkLayerWakeProgress.arpBurst; rw [hs1]
    have hol : s1.owed_len = s.owed_len := by rw [hs1]
    unfold LinkLayerWakeProgress.linkBurst; rw [hcore, hdu, hrs, harp, hol]
  · unfold LinkLayerWakeProgress.dadRetryRank
    rw [htake]
    have hsum := LinkLayerWakeProgress.sum_map_set_add LinkLayerWakeProgress.dadRetryWeight
      (s.nd.own.val.take s.nd.own_len.val) idx.val o' hti
    rw [hL] at hsum
    have hs0 : o.dad.sent = 0#u32 := UScalar.eq_of_val_eq hsent0
    have hnow := s.now.hBounds
    have hw' : LinkLayerWakeProgress.dadRetryWeight o' = 2 ^ 64 - 1 - s.now.val := by
      simp [LinkLayerWakeProgress.dadRetryWeight, o', hst, hs0]
    have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
    have hw : 2 ^ 64 - 1 - s.now.val < LinkLayerWakeProgress.dadRetryWeight o := by
      unfold LinkLayerWakeProgress.dadRetryWeight
      simp only [hst, hs0, ↓reduceIte]
      cases hr : o.refused with
      | Never => simp only; omega
      | At t =>
        have := hpass t hr
        have ht := t.hBounds
        simp only; simp only [UScalar.size, UScalarTy.numBits] at hnow ht; omega
    simp only [UScalar.size, UScalarTy.numBits] at hnow
    omega

private theorem unsent_run_of_emit_run {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {w : _root_.Link.Bytes}
    {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = [])
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = [])
    (hu : es.flatMap (_root_.Link.Calls.rfc c).up = [])
    (hd : es.flatMap (_root_.Link.Calls.rfc c).down = [.frame w])
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hnd : FramesNotDad c es)
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ es',
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es' q' ∧
      es'.flatMap (_root_.Link.Calls.rfc c).below = [.deviceRefused (readSendRefusal f)] ∧
      es'.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es'.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es'.flatMap (_root_.Link.Calls.rfc c).down = [.deviceRequest] ∧
      (∀ e ∈ es', (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t) := by
  induction hrun with
  | nil _ => simp at hd
  | snoc hpre hstep ih =>
    rename_i l0 q0 q1 e0
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_eq_nil_iff] at hb ha hu
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hd
    have ht_pre : ∀ e ∈ l0, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t :=
      fun e he => ht e (List.mem_append_left _ he)
    have ht_e0 := ht e0 (List.mem_append_right _ (List.mem_singleton_self _))
    cases hd0 : (_root_.Link.Calls.rfc c).down e0 with
    | nil =>
      rw [hd0, List.append_nil] at hd
      obtain ⟨es0', hrun0', hb0', ha0', hu0', hd0', ht0'⟩ := ih hb.1 ha.1 hu.1 hd ht_pre
        (fun e he => hnd e (List.mem_append_left _ he))
      refine ⟨es0' ++ [e0], .snoc hrun0' hstep, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatMap_append, hb0', hb.2]
      · simp [List.flatMap_append, ha0', ha.2]
      · simp [List.flatMap_append, hu0', hu.2]
      · simp [List.flatMap_append, hd0', hd0]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht0' e h1
        · rw [List.mem_singleton] at h2; subst h2; exact ht_e0
    | cons d0 ds0 =>
      rw [hd0] at hd
      have hlen := congrArg List.length hd
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hpre_d : l0.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      have hds0 : ds0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hpre_d, hds0, List.nil_append, List.cons.injEq] at hd
      have hd0' : (_root_.Link.Calls.rfc c).down e0 = [.frame w] := by rw [hd0, hd.1, hds0]
      obtain ⟨d, hstep', hbe', hae', hue', hde', hte'⟩ :=
        ownRefused_of_step hstep
          (hnd e0 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hd0']; simp))
          hb.2 ha.2 hu.2 hd0' f
      refine ⟨l0 ++ [.deviceRefusedOwn (readSendRefusal f) d], .snoc hpre hstep', ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatMap_append, hb.1, hbe']
      · simp [List.flatMap_append, ha.1, hae']
      · simp [List.flatMap_append, hu.1, hue']
      · simp [List.flatMap_append, hpre_d, hde']
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht_pre e h1
        · rw [List.mem_singleton] at h2; subst h2; rw [hte']; exact ht_e0

private theorem nd_ready_len_zero_of_nd (s next : ArrayLink) (now : U64)
    (same : next.nd = s.nd)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem next now = ok 0#usize := by
  have nextOwn : next.nd.own_len.val ≤ 4 := by rw [same]; exact hown
  obtain ⟨len1, dad1, ns1, src1, rs1, hdad1, hns1, hsrc1, hrs1, hrl1, -, -, -, -, -, hiff1⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s now hown
  rw [hzero, ok.injEq] at hrl1; subst hrl1
  obtain ⟨hdad1_eq, hns1_eq, hrs1_f⟩ := hiff1.mp rfl
  obtain ⟨dad1', hdad1', -, -, hdad1_all⟩ := LinkLayerNdWire.ready_dad_spec s now hown
  rw [hdad1, ok.injEq] at hdad1'; subst hdad1'
  obtain ⟨ns1', src1', hsrc1', hns1', -, -, hns1_all⟩ := LinkLayerNdWire.ready_ns_spec s now hown
  rw [hsrc1, ok.injEq] at hsrc1'; subst hsrc1'; rw [hns1, ok.injEq] at hns1'; subst hns1'
  obtain ⟨rs1', hrs1', hrs1_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  rw [hrs1, ok.injEq] at hrs1'; subst hrs1'
  obtain ⟨len2, dad2, ns2, src2, rs2, hdad2, hns2, hsrc2, hrs2, hrl2, -, -, -, -, -, hiff2⟩ :=
    LinkLayerNdWire.nd_ready_len_spec next now nextOwn
  obtain ⟨dad2', hdad2', hdad2_le, hdad2_lt, -⟩ := LinkLayerNdWire.ready_dad_spec next now nextOwn
  rw [hdad2, ok.injEq] at hdad2'; subst hdad2'
  have hdad2_eq : dad2.val = next.nd.own_len.val := by
    by_contra hne
    have hlt : dad2.val < next.nd.own_len.val := by omega
    obtain ⟨o, ho, hst, hsent, hlast⟩ := hdad2_lt hlt
    have inside : dad2.val < dad1.val := by rw [hdad1_eq, ← same]; exact hlt
    apply hdad1_all dad2.val inside o (by rwa [same] at ho)
    exact ⟨hst, by rwa [same] at hsent, by rwa [same] at hlast⟩
  obtain ⟨ns2', src2', hsrc2', hns2', hns2_le, hns2_lt, -⟩ := LinkLayerNdWire.ready_ns_spec next now nextOwn
  rw [hsrc2, ok.injEq] at hsrc2'; subst hsrc2'; rw [hns2, ok.injEq] at hns2'; subst hns2'
  have hsrc_eq : src2 = src1 := by
    rw [same, hsrc1, ok.injEq] at hsrc2; exact hsrc2.symm
  have hns2_eq : ns2.val = 8 := by
    by_contra hne
    have hlt : ns2.val < 8 := by change ns2.val ≤ 8 at hns2_le; omega
    obtain ⟨hsnz, n, hn, hpred⟩ := hns2_lt hlt
    rcases hns1_all hns1_eq with hs0 | hnone
    · exact hsnz (hsrc_eq.trans hs0)
    · apply hnone ns2.val hlt n (by rwa [same] at hn)
      simpa only [LinkLayerNdWire.nsReadyPred, same] using hpred
  obtain ⟨rs2', hrs2', hrs2_iff⟩ := LinkLayerNdWire.ready_rs_spec next now
  rw [hrs2, ok.injEq] at hrs2'; subst hrs2'
  have hrs2_f : rs2 = false := by
    cases h : rs2 with
    | false => rfl
    | true =>
      have hp := hrs2_iff.mp h
      have ht := hrs1_iff.mpr (by simpa only [LinkLayerNdWire.rsReadyPred, same] using hp)
      rw [hrs1_f] at ht; cases ht
  have hlen2_0 : len2.val = 0 := hiff2.mpr ⟨hdad2_eq, hns2_eq, hrs2_f⟩
  rw [hrl2]; congr 1; exact UScalar.eq_of_val_eq hlen2_0

private theorem nd_ready_len_zero_with_due (s : ArrayLink) (d now : U64)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem { s with due := d } now = ok 0#usize :=
  nd_ready_len_zero_of_nd s { s with due := d } now rfl hown hzero

private theorem nd_na_len_le_96 (out_nd : ndwire.NdOut) (n_len : Usize)
    (hhdr : ∃ r s o target, out_nd.header = .NeighborAdvertisement r s o target)
    (hn : fictionet_layer_link.Link.owed_len_of Mem (.Nd out_nd) = ok n_len) :
    n_len.val ≤ 96 := by
  obtain ⟨r, s, o, target, hhdr⟩ := hhdr
  unfold fictionet_layer_link.Link.owed_len_of at hn
  dsimp only at hn
  unfold ndwire.packet_len ndwire.fixed_len at hn
  rw [hhdr] at hn
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h0 : (0#usize).val = 0 := rfl
  have h8 : (8#usize).val = 8 := rfl
  have h24 : (24#usize).val = 24 := rfl
  cases hopt : out_nd.option with
  | Nothing =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega
  | Source | Target =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 8#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega

private theorem countP_set_local {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      (l.set i v).countP p + (if p (l[i]'hi) then 1 else 0) = l.countP p + (if p v then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := countP_set_local p xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at ih ⊢
    omega

private theorem sum_map_set_local {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      ((l.set i v).map f).sum + f (l[i]'hi) = (l.map f).sum + f v
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := sum_map_set_local f xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢
    omega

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

private theorem emit_dad_burst_lt {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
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

private theorem emit_ns_burst_lt {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize) (out out' : Slice U8)
    (hplace : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hready : LinkLayerNdWire.nsReadyPred s s.now n)
    (hemit : discovery.Link.emit_ns Mem s s.now place out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  obtain ⟨hn_nz, hn_want, -⟩ := hready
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
      rw [hn'_a, hnz_b, hn'_r]; simp only [Bool.false_eq_true, ↓reduceIte]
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
    | Nd out_x =>
      dsimp only
      cases out_x.target_link with
      | Known => rfl
      | Resolve =>
        dsimp only
        rw [hcache'_val, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
        apply not_congr
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        constructor
        · rintro ⟨nb, hnb, h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self] at h1 h2
            have ha' : n'.address = n.address := by dsimp only [n']; rw [heneq]
            rw [ha'] at h1 h2; exact ⟨n, hn_mem, h1, h2⟩
          · rw [List.getElem_set_ne (Ne.symm hjp)] at h1 h2
            exact ⟨s.nd.cache.val[j]'hj8, List.getElem_mem hj8, h1, h2⟩
        · rintro ⟨nb, hnb, h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj' : j < (s.nd.cache.val.set place.val n').length := by rw [List.length_set]; exact hj
          by_cases hjp : j = place.val
          · subst hjp
            have hnb_eq : s.nd.cache.val[place.val]'hj = n := hget_c
            rw [hnb_eq] at h1 h2
            refine ⟨n', List.mem_iff_getElem.mpr ⟨place.val, hj', by simp⟩, ?_, ?_⟩
            · dsimp only [n']; rw [heneq]; exact h1
            · dsimp only [n']; rw [heneq]; exact h2
          · refine ⟨s.nd.cache.val[j]'hj,
              List.mem_iff_getElem.mpr ⟨j, hj', by simp [List.getElem_set_ne (Ne.symm hjp)]⟩, h1, h2⟩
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

private theorem emit_rs_burst_lt {s s' : ArrayLink} (out out' : Slice U8)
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

private theorem write_request_burst_lt {s s' : ArrayLink} (idx : Usize) (out out' : Slice U8)
    (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx) (hidx_lt : idx.val < 8)
    (hwr : fictionet_layer_link.Link.write_request Mem s out = ok (s', out')) :
    LinkLayerWakeProgress.linkBurst s' < LinkLayerWakeProgress.linkBurst s := by
  obtain ⟨idx', hidx', -, hok, -⟩ := wanted_spec s s.now
  rw [hwanted, ok.injEq] at hidx'; subst hidx'
  obtain ⟨-, -, n, hn_get, hku, hwy, -⟩ := hok hidx_lt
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
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
  rw [ok.injEq, Prod.mk.injEq] at hwr
  obtain ⟨hs'_eq, -⟩ := hwr
  let n_new : Neighbour := { n1 with want := .No, asked := .At s.now }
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
    let p : Neighbour → Bool := fun n => match n.kept, n.want with | .Unresolved, .Yes => true | _, _ => false
    change (s.neighbours.val.set idx.val n_new).countP p < s.neighbours.val.countP p
    have hc := countP_set_local p s.neighbours.val idx.val n_new (by omega)
    rw [hget_nb] at hc
    have hk_eq : n_new.kept = .Unresolved := by dsimp only [n_new]; rw [hn1_eq]; exact hku
    have hw_eq : n_new.want = .No := rfl
    have hpn : p n = true := by dsimp only [p]; simp [hku, hwy]
    have hpn' : p n_new = false := by dsimp only [p]; simp [hk_eq, hw_eq]
    rw [hpn, hpn'] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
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

/-! ### Unconditional `now`, `rsFields`, and `SolicitAtInv` preservation across all `Link` operations -/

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

private def tuple17NowRs (r : LinkTuple17) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, n, _, _, _, _, _, _, now_v, _, _, _) := r
  (now_v, rsFields n)

private def tuple38NowRs (r : LinkTuple38) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, i20, _, _, _) := r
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

private theorem owe_up_now_rs {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.owe_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

private theorem pop_owed_now_rs {s s' : ArrayLink} {off : Usize} {item : Owed}
    (h : Link.pop_owed Mem s off = ok (item, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

private theorem owe_now_rs {s s' : ArrayLink} {item : Owed} {b : Bool}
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

private theorem schedule_now_rs {s s' : ArrayLink} {at' : U64}
    (h : Link.schedule Mem s at' = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩)

private theorem note_ns_evicted_now_rs {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

private theorem drop_router_rs {n n' : ArrayNd} {r : U128}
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

private theorem set_dest_rs {n n' : ArrayNd} {dst hop : U128}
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

private theorem remove_router_now_rs {s s' : ArrayLink} {r : U128}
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

private theorem drop_owed_na_to_now_rs {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkTuple17),
      discovery.Link.drop_owed_na_to_loop Mem st dst size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  rcases res with ⟨_, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

private theorem drop_owed_na_now_rs {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.drop_owed_na Mem s addr = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkTuple17),
      discovery.Link.drop_owed_na_loop Mem st addr size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_loop
    unfold discovery.Link.drop_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  rcases res with ⟨_, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

private theorem expire_anycast_owed_now_rs {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkTuple17),
      discovery.Link.expire_anycast_owed_loop Mem st now size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.expire_anycast_owed_loop
    unfold discovery.Link.expire_anycast_owed_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  rcases res with ⟨_, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

private theorem resolve_owed_na_now_rs {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkTuple17),
      discovery.Link.resolve_owed_na_loop Mem st now dst link size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
    rcases res with ⟨_, _, _, _, _, _, n_v, _, _, _, _, _, _, now_v, _, _, _⟩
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

private theorem apply6_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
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
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.now = s1.now ∧ rsFields s2.nd = rsFields s1.nd := by
    split at hs2
    · obtain ⟨⟨_, s3⟩, how, hs2⟩ := bind_ok_elim hs2
      have ha := owe_up_now_rs how
      have hb := drop_owed_na_to_now_rs hs2
      exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl⟩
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
      have h3 := note_ns_evicted_now_rs hne
      exact ⟨h3.1.trans (h2.1.trans h1.1), by simpa [rsFields] using h3.2.trans (h2.2.trans h1.2)⟩
    · rw [ok.injEq] at h; rw [← h]
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | some en =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
        have h3 : s3.now = s2.now ∧ rsFields s3.nd = rsFields s2.nd := by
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
        exact ⟨h5.1.trans (h3.1.trans (h2.1.trans h1.1)),
               h5.2.trans (h3.2.trans (h2.2.trans h1.2))⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : s3.now = s2.now ∧ rsFields s3.nd = rsFields s2.nd := by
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
      exact ⟨h5.1.trans (h3.1.trans (h2.1.trans h1.1)),
             h5.2.trans (h3.2.trans (h2.2.trans h1.2))⟩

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
  cases hr : n.entry.reach <;> rw [hr] at h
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

private theorem timers_now_solicit {s s' : ArrayLink} {now : U64}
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
  have hloop1 : ∀ (st : ArrayLink) (pl : Usize) (res : LinkTuple17),
      discovery.Link.timers_loop1 Mem st now pl = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st pl res, f st pl = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  rcases res0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, now0, _, _, _⟩
  obtain ⟨res1, hl1, h⟩ := bind_ok_elim h
  have hn1 := Prod.mk.inj (hloop1 _ 0#usize res1 hl1)
  rcases res1 with ⟨_, _, _, _, _, _, n0, _, _, _, _, _, _, now1, _, _, _⟩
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
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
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

private theorem resolve6_now_solicit {s s' : ArrayLink} {now : U64} {addr : U128}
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

private theorem drop_oldest_unresolved_now_rs {s s' : ArrayLink}
    (h : discovery.Link.drop_oldest_unresolved Mem s = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size k res,
      discovery.Link.drop_oldest_unresolved_loop Mem m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size k = ok res →
      res.now = i6 ∧ rsFields res.nd = rsFields n := by
    intro m a t i t1 i1 n t2 i2 i3 a1 i4 i5 i6 i7 w i8 size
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
  exact hloop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem prune_owed_now_solicit {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') :
    s'.now = s.now ∧ (SolicitAtInv s → SolicitAtInv s') := by
  have hloop0 : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkTuple17),
      discovery.Link.prune_owed_loop0 Mem st now size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.prune_owed_loop0
    unfold discovery.Link.prune_owed_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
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
  have hloop1 : ∀ (size : Usize) (st : ArrayLink) (j : Usize) (res : LinkTuple17),
      discovery.Link.prune_owed_loop1 Mem st size j = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.prune_owed_loop1
    unfold discovery.Link.prune_owed_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple17) =>
        ∀ st j res, f st j = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple17 => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st j res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        obtain ⟨j1, -, hres⟩ := bind_ok_elim hres
        exact ih st j1 res hres
      | Nd _ =>
        dsimp only at hres
        split at hres
        · obtain ⟨j1, -, hres⟩ := bind_ok_elim hres
          exact ih st j1 res hres
        · obtain ⟨o, -, hres⟩ := bind_ok_elim hres
          cases o with
          | none =>
            dsimp only at hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            split at hres
            · obtain ⟨j1, -, hres⟩ := bind_ok_elim hres
              exact ih st j1 res hres
            · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
              obtain ⟨_, -, hres⟩ := bind_ok_elim hres
              obtain ⟨_, -, hres⟩ := bind_ok_elim hres
              split at hres
              · obtain ⟨st1, hdrop, hres⟩ := bind_ok_elim hres
                have hd := drop_oldest_unresolved_now_rs hdrop
                exact (ih st1 j res hres).trans (Prod.ext hd.1 hd.2)
              · obtain ⟨j1, -, hres⟩ := bind_ok_elim hres
                have hr := ih _ j1 res hres
                exact hr
          | some _ =>
            dsimp only at hres
            obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨j1, -, hres⟩ := bind_ok_elim hres
            have hr := ih _ j1 res hres
            exact hr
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
  rcases res0 with ⟨_, _, _, _, _, _, n_v0, _, _, _, _, _, _, now_v0, _, _, _⟩
  have hn0_eq := Prod.mk.inj hn0
  obtain ⟨res1, hlp1, h⟩ := bind_ok_elim h
  have hn1 := hloop1 (Slice.len sl) _ 0#usize res1 hlp1
  rcases res1 with ⟨_, _, _, _, _, _, n_v1, _, _, _, _, _, _, now_v1, _, _, _⟩
  have hn1_eq := Prod.mk.inj hn1
  rw [← ok.injEq.mp h]
  refine ⟨hn1_eq.1.trans (hn0_eq.1.trans (h2.1.trans h1.1)), fun hsol => ?_⟩
  exact solicitAtInv_of_rsFields (hn1_eq.2.trans (hn0_eq.2.trans h2.2)) (h1.2 hsol)

private theorem confirm6_rs_eq {s s' : ArrayLink} {now : U64} {cf : fictionet_interface_packets.Confirm}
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

private theorem request_preserves_solicitAtInv {s s' : ArrayLink} {now : U64}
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
                exact u64_saturating_add_val now delay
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

private theorem arrive_preserves_solicitAtInv {s s' : ArrayLink} {now : U64}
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
          obtain ⟨_, s1, hl1, ha⟩ := bind_pair_ok_elim ha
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
        · obtain ⟨_, -, hs⟩ := bind_ok_elim hs
          obtain ⟨_, -, hs⟩ := bind_ok_elim hs
          obtain ⟨s1, ha1, hs⟩ := bind_ok_elim hs
          have hso1 : SolicitAtInv s1 := solicitAtInv_of_rsFields (apply6_now_rs ha1).2 hso
          obtain ⟨_, -, hs⟩ := bind_ok_elim hs
          obtain ⟨⟨s2, _, _⟩, hs2, hs⟩ := bind_ok_elim hs
          have hso2 : SolicitAtInv s2 := by
            split at hs2
            · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
              rw [ok.injEq, Prod.mk.injEq] at hs2; rw [← hs2.1]; exact hso1
            · obtain ⟨o, -, hs2⟩ := bind_ok_elim hs2
              cases o with
              | none =>
                dsimp only at hs2
                obtain ⟨s3, hr3, hs2⟩ := bind_ok_elim hs2
                have hso3 := (resolve6_now_solicit hr3).2 hso1
                obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
                obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
                obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
                obtain ⟨l, hl, hs2⟩ := bind_ok_elim hs2
                rw [ok.injEq, Prod.mk.injEq] at hs2; rw [← hs2.1]
                split at hl
                · exact solicitAtInv_of_rsFields (drop_oldest_unresolved_now_rs hl).2 hso3
                · rw [ok.injEq] at hl; rw [← hl]; exact hso3
              | some _ =>
                rw [ok.injEq, Prod.mk.injEq] at hs2; rw [← hs2.1]; exact hso1
          obtain ⟨_, -, hs⟩ := bind_ok_elim hs
          have how_nd : ∀ (st0 st1 : ArrayLink) (out : ndwire.NdOut) (b : Bool),
              discovery.Link.owe_nd Mem st0 out = ok (b, st1) → rsFields st1.nd = rsFields st0.nd := by
            intro st0 st1 out b ho
            unfold discovery.Link.owe_nd at ho
            obtain ⟨_, -, ho⟩ := bind_ok_elim ho
            split at ho
            · exact (owe_now_rs ho).2
            · rw [ok.injEq, Prod.mk.injEq] at ho; rw [← ho.2]
          split at hs <;> (
            obtain ⟨_, s3, ho, hs⟩ := bind_pair_ok_elim hs
            rw [ok.injEq] at hs; rw [← hs]
            exact solicitAtInv_of_rsFields (how_nd s2 s3 _ _ ho) hso2)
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
      obtain ⟨_, -, hd⟩ := bind_ok_elim hd
      obtain ⟨s1, hs1, hd⟩ := bind_ok_elim hd
      have hso1 : SolicitAtInv s1 := by
        split at hs1
        · exact (prune_owed_now_solicit hs1).2 hso
        · rw [ok.injEq] at hs1; rw [← hs1]; exact hso
      obtain ⟨_, -, hd⟩ := bind_ok_elim hd
      split at hd
      · rw [ok.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hso1
      · split at hd
        · obtain ⟨s2, ht2, hd⟩ := bind_ok_elim hd
          have hso2 := (timers_now_solicit ht2).2 hso1
          obtain ⟨_, -, hd⟩ := bind_ok_elim hd
          obtain ⟨s3, hs3, hd⟩ := bind_ok_elim hd
          have hso3 : SolicitAtInv s3 := by
            split at hs3
            · exact (prune_owed_now_solicit hs3).2 hso2
            · rw [ok.injEq] at hs3; rw [← hs3]; exact hso2
          obtain ⟨_, -, hd⟩ := bind_ok_elim hd
          split at hd
          · rw [ok.injEq, Prod.mk.injEq] at hd; rw [← hd.2]; exact hso3
          · exact hread_branch s3 env hso3 hd
        · exact hread_branch s1 env hso1 hd
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = ok (a, s') at h
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  rw [hmed] at h
  have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth] at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  rw [advance_spec, ok.injEq] at hadv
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
              · exact (prune_owed_now_solicit hs2a).2 hso1
              · rw [ok.injEq] at hs2a; rw [← hs2a]; exact hso1
            obtain ⟨_, -, haf⟩ := bind_ok_elim haf
            dsimp only at haf
            split at haf
            · rw [ok.injEq] at haf; rw [← haf]; exact hso2a
            · exact solicitAtInv_of_rsFields (harp_rs s2a s2 _ _ haf) hso2a
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1
        | some inp =>
          dsimp only at h
          split at h
          · obtain ⟨b, s2, hdisc, h⟩ := bind_pair_ok_elim h
            split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hdisc_step s1 s2 _ _ _ b hdisc hso1)
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hso1

private theorem arp_owe_up_now_eq {s after : ArrayLink} {item : fictionet_layer_link.OwedUp}
    {accepted : Bool} (read : Link.owe_up Mem s item = ok (accepted, after)) :
    after.now = s.now := by
  unfold Link.owe_up at read
  split at read
  · obtain ⟨_, _, read⟩ := bind_ok_elim read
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
            · obtain ⟨accepted, queued, pushed, update⟩ := bind_pair_ok_elim update
              have queuedClock := arp_owe_up_now_eq pushed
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

private theorem request_header_now_eq {s s' : ArrayLink}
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

private theorem prepare_now_eq {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : s.now.val = max s₀.now.val now.val := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  have hnow1 : s1.now.val = max s₀.now.val now.val := by
    rw [advance_spec, ok.injEq] at hadv; rw [← hadv]
    exact advance_now_val s₀ now
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.now = s1.now := by
    split at hs2
    · exact (timers_now_solicit hs2).1
    · rw [ok.injEq] at hs2; rw [← hs2]
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have h3 : s3.now = s2.now := by
    split at hs3
    · exact (prune_owed_now_solicit hs3).1
    · rw [ok.injEq] at hs3; rw [← hs3]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  have h4 : s.now = s3.now := by
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          · have := request_header_now_eq h; exact this
      · split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · exact request_header_now_eq h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  rw [h4, h3, h2]; exact hnow1

private theorem prepare_now_ge {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : now.val ≤ s.now.val := by
  rw [prepare_now_eq h]; exact le_max_right _ _

private theorem prepare_at_output_now {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : linkLayer.prepare s₀ s.now = ok (o, s) := by
  have heq_now : s.now.val = max s₀.now.val now.val := prepare_now_eq h
  have hadv_eq : Link.advance Mem s₀ s.now = Link.advance Mem s₀ now := by
    rw [advance_spec, advance_spec]
    congr 1; congr 1
    apply UScalar.eq_of_val_eq
    rw [advance_now_val, advance_now_val, heq_now]
    omega
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ s.now = ok (o, s)
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h ⊢
  rw [hadv_eq]
  exact h

private def v6DummyState (q : _root_.Link.Calls.State) (t : Nat) (hop dst : _root_.Link.Nd.Ip6) (m0 : Bool) :
    _root_.Link.Calls.State :=
  let qt0 := { q.at t with nd := { q.nd with missedDeadline := m0 } }
  let q_pre0 := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
      _root_.Link.Nd.isUnspecified dst then qt0
    else { qt0 with nd := { qt0.nd with dest := qt0.nd.dest.sent dst hop } }
  if _root_.Link.Nd.isMulticast hop then q_pre0
  else match q.nd.cache hop with
    | some en =>
        let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
        { q_pre0 with nd := (q_pre0.nd.setEntry t hop ns.1 false).act hop ns.2 }
    | none => q_pre0

private theorem v6DummyState_spec (q : _root_.Link.Calls.State) (t : Nat) (hop dst : _root_.Link.Nd.Ip6) (m0 : Bool) :
    let qt0 := { q.at t with nd := { q.nd with missedDeadline := m0 } }
    let q_pre0 := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
        _root_.Link.Nd.isUnspecified dst then qt0
      else { qt0 with nd := { qt0.nd with dest := qt0.nd.dest.sent dst hop } }
    if _root_.Link.Nd.isMulticast hop then v6DummyState q t hop dst m0 = q_pre0
    else ∀ en, q.nd.cache hop = some en →
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      v6DummyState q t hop dst m0 = { q_pre0 with nd := (q_pre0.nd.setEntry t hop ns.1 false).act hop ns.2 } := by
  dsimp only [v6DummyState]
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro en hc; rw [hc]

private theorem send6_step_extract {c : _root_.Link.Calls.Config}
    {q q_out : _root_.Link.Calls.State} {t : Nat}
    {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q (.send6 t f hop r w) q_out) :
    hop.toList = f.nextHop ∧ r.src = c.station.recog.station ∧ r.tag = none ∧
    _root_.Link.Nd.Ipv6Encodes q.nd.vars.linkMtu hop f.bytes r w ∧
    (_root_.Link.Nd.isMulticast hop = false →
      ∃ en m', q.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m') := by
  obtain ⟨-, -, -, hhop_list, -, hr_src, hr_tag, hipv6_enc, _, -, hrest⟩ := hstep
  refine ⟨hhop_list, hr_src, hr_tag, hipv6_enc, fun hmc => ?_⟩
  simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨en, m', hcache_q, hne_inc, hlink, hrdst, -⟩ := hrest
  exact ⟨en, m', hcache_q, hne_inc, hlink, hrdst⟩

private theorem wrap_v6_extract_eth {c : _root_.Link.Calls.Config}
    {s s1 : ArrayLink} {q q1 : _root_.Link.Calls.State} {m : Bool}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val)
    (hwrap6 : Link.wrapping6 Mem s now (core.num.U128.from_be_bytes a) out = ok s1)
    (hs1_addr : s1.address = s.address)
    (hq1_clk : q1.arp.clock = max s.now.val now.val) (hq1_en : q1.nd.ipv6Disabled = false)
    (hq1_pre : LinkLayerState.Sending6Pre q q1 (ip6Of (core.num.U128.from_be_bytes a)) (max s.now.val now.val))
    (hm_at : _root_.Link.Calls.missedAt c q1.nd (max s.now.val now.val) m) :
    ∃ out' r,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') ∧
      out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      (ip6Of (core.num.U128.from_be_bytes a)).toList = a.val.map _root_.Link.ofWire ∧
      r.src = c.station.recog.station ∧
      r.tag = none ∧
      _root_.Link.Nd.Ipv6Encodes q1.nd.vars.linkMtu (ip6Of (core.num.U128.from_be_bytes a))
        ((out.val.drop 14).map _root_.Link.ofWire) r
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0) ∧
      (_root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) = false →
        ∃ en m', q1.nd.cache (ip6Of (core.num.U128.from_be_bytes a)) = some en ∧
          en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m') := by
  obtain ⟨out', r, hwrap_ok, hout'_len, hdrop14, hstep_dummy⟩ :=
    LinkLayerNdWire.wrap_v6_eth_spec inv rq a hhop hd hhdr now out hout_ge hout_eq
      s1 q1 (v6DummyState q1 (max s.now.val now.val) (ip6Of (core.num.U128.from_be_bytes a))
        (_root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24) m)
      m hwrap6 hs1_addr hq1_clk.le hq1_en hq1_pre hm_at
      (by
        generalize (ip6Of (core.num.U128.from_be_bytes a)) = hop
        exact v6DummyState_spec q1 (max s.now.val now.val) hop
          (_root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24) m)
  obtain ⟨hhop_list, hr_src, hr_tag, hipv6_enc, hunic⟩ := send6_step_extract hstep_dummy
  exact ⟨out', r, hwrap_ok, hout'_len, hdrop14, hhop_list, hr_src, hr_tag, hipv6_enc, hunic⟩

private theorem wrap_v6_step_join {c : _root_.Link.Calls.Config}
    {q1 q' : _root_.Link.Calls.State} {t : Nat}
    {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    {m : Bool} {es_post : List _root_.Link.Calls.Ev}
    (hq1_clk : q1.arp.clock = t)
    (hq1_en : q1.nd.ipv6Disabled = false) (hbare : c.bareIp = false)
    (hfresh : ∀ en, q1.nd.cache hop = some en → en.reach = .reachable →
      t < q1.nd.since hop + q1.nd.vars.reachableTime)
    (hhop_list : hop.toList = f.nextHop)
    (hr_src : r.src = c.station.recog.station)
    (hr_tag : r.tag = none)
    (hipv6_enc : _root_.Link.Nd.Ipv6Encodes q1.nd.vars.linkMtu hop f.bytes r w)
    (hm_at : _root_.Link.Calls.missedAt c q1.nd t m)
    (hunic : _root_.Link.Nd.isMulticast hop = false →
      ∃ en m', q1.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m')
    (hrun_post :
      let dst := _root_.Link.Nd.ip6At f.bytes 24
      let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
      let q_d := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
          _root_.Link.Nd.isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      let q_send :=
        if _root_.Link.Nd.isMulticast hop then q_d
        else match q1.nd.cache hop with
          | some en =>
              if en.reach ≠ .incomplete then
                let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                { q_d with nd := (q_d.nd.setEntry t hop ns.1 false).act hop ns.2 }
              else q_d
          | none => q_d
      Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q') :
    ∃ q_mid,
      _root_.Link.Calls.Step c q1 (.send6 t f hop r w) q_mid ∧
      Machines.Rfc.Runs (fun x => x = q_mid) (_root_.Link.Calls.Step c) es_post q' := by
  have hq1_at : q1.at t = q1 := by
    unfold _root_.Link.Calls.State.at
    cases q1 with
    | mk arp addrs4 dups nd =>
      cases arp; simp only at hq1_clk; subst hq1_clk; rfl
  let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true =>
    have hrun_post' : Machines.Rfc.Runs (fun x => x = qt) (_root_.Link.Calls.Step c) es_post q' := by
      simpa only [hmc, Bool.true_or, ↓reduceIte] using hrun_post
    refine ⟨qt, ⟨by rw [hq1_clk], hbare, hq1_en, hhop_list, hfresh, hr_src, hr_tag, hipv6_enc, m, hm_at, ?_⟩, hrun_post'⟩
    simp only [hmc, Bool.true_or, ↓reduceIte, hq1_at]; rfl
  | false =>
    obtain ⟨en, m', hcache_q1, hne_inc, hlink, hrdst⟩ := hunic hmc
    cases hdu : (_root_.Link.Nd.isMulticast (_root_.Link.Nd.ip6At f.bytes 24) ||
        _root_.Link.Nd.isUnspecified (_root_.Link.Nd.ip6At f.bytes 24)) with
    | true =>
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      let qm : _root_.Link.Calls.State := { qt with nd := (qt.nd.setEntry t hop ns.1 false).act hop ns.2 }
      have hrun_post' : Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es_post q' := by
        simpa only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte, hcache_q1, eq_true hne_inc] using hrun_post
      refine ⟨qm, ⟨by rw [hq1_clk], hbare, hq1_en, hhop_list, hfresh, hr_src, hr_tag, hipv6_enc, m, hm_at, ?_⟩, hrun_post'⟩
      simp only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨en, m', hcache_q1, hne_inc, hlink, hrdst, ?_⟩
      dsimp only [qm, qt, ns]; rw [hq1_at]
    | false =>
      let qt2 : _root_.Link.Calls.State :=
        { qt with nd := { qt.nd with dest := qt.nd.dest.sent (_root_.Link.Nd.ip6At f.bytes 24) hop } }
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      let qm : _root_.Link.Calls.State := { qt2 with nd := (qt2.nd.setEntry t hop ns.1 false).act hop ns.2 }
      have hrun_post' : Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es_post q' := by
        simpa only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte, hcache_q1, eq_true hne_inc] using hrun_post
      refine ⟨qm, ⟨by rw [hq1_clk], hbare, hq1_en, hhop_list, hfresh, hr_src, hr_tag, hipv6_enc, m, hm_at, ?_⟩, hrun_post'⟩
      simp only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨en, m', hcache_q1, hne_inc, hlink, hrdst, ?_⟩
      dsimp only [qm, qt2, qt, ns]; rw [hq1_at]

/-- Complete IPv6 `wrap` bridge wiring `LinkLayerNdWire.header_v6_spec` +
`LinkLayerNdCore.wrapping6_spec` + `LinkLayerNdWire.wrap_v6_eth_spec` + `CleanAt` preservation. -/
theorem wrap_v6_full {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : linkLayer.header s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val) :
    ∃ s1 out' es q1,
      linkLayer.wrap s now rq out = ok (s1, out') ∧
      out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above =
        [.send ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down =
        [.frame ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      q1.arp.clock = max s.now.val now.val ∧
      StateInv c s1 q1 ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 (max s.now.val now.val)) := by
  obtain ⟨o, ho, hnow, -, -⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
  change linkLayer.header s rq = ok o at ho
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨rfl, -, haddr_nz, hne1, ⟨toMac, hdst⟩, hnot_stale_fill⟩ := hnow _ rfl
  let addr := core.num.U128.from_be_bytes a
  have ha16 : a.val.length = 16 := a.property
  have hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = addr →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ addr ≠ 1#u128 := by
    intro nb hnb_mem hnb_addr hnb_stale
    refine ⟨?_, hne1⟩
    by_cases hff : a.val[0]'(by omega) = 255#u8
    · exfalso
      have hm := (LinkLayerNdWire.isMulticast_from_be_bytes a).mpr hff
      rw [isMulticast_ip6Of, decide_eq_true_eq] at hm
      have hnm := inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      rw [hnb_addr] at hnm; exact hnm hm
    · obtain ⟨b, hb, hb_iff⟩ := LinkLayerNdWire.stale_would_fill_active_spec s a
      rw [hnot_stale_fill, ok.injEq] at hb; subst hb
      by_contra hge
      have hge8 : activeCount s.nd.cache.val + 1 ≥ 8 := by omega
      have hen : nd.Nd.entry Mem s.nd addr = ok (some nb.entry) := by
        obtain ⟨oe, hoe, -, hnone_e⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
        cases oe with
        | none =>
          exfalso
          have hall := (hnone_e rfl).resolve_left haddr_nz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
          have h8 : s.nd.cache.val.length = 8 := s.nd.cache.property
          exact hall j (by omega) _ (List.getElem?_eq_getElem hj) hnb_addr
        | some en =>
          obtain ⟨oe', hoe', hsome_e, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
          rw [hoe, ok.injEq] at hoe'; subst hoe'
          obtain ⟨-, i, hi, nb', hnb'_get, hnb'_addr, hnb'_en⟩ := hsome_e en rfl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
          have h8 : s.nd.cache.val.length = 8 := s.nd.cache.property
          by_cases hij : i = j
          · subst hij
            rw [List.getElem?_eq_getElem hj] at hnb'_get; cases hnb'_get
            rw [hnb'_en]; exact hoe
          · exfalso
            exact inv.cache_nodup i j hi (by omega) hij nb' _ hnb'_get (List.getElem?_eq_getElem hj)
              (hnb'_addr ▸ haddr_nz) (hnb_addr ▸ haddr_nz) (hnb'_addr.trans hnb_addr.symm)
      have htrue := hb_iff.mpr ⟨hff, ⟨nb.entry, hen, hnb_stale⟩, hge8⟩
      cases htrue
  obtain ⟨s1, es_pre, q1, m, es_post, q', hwrap6, hrun_pre, hsil_pre, hq1_clk, hq1_en, hq1_pre,
      hm_at, hrun_post, hsil_post, inv'⟩ :=
    LinkLayerNdCore.wrapping6_spec inv now addr out haddr_nz hstale_active
  have hs1_addr : s1.address = s.address := by
    have h1 : macOf s1.address = macOf s.address := inv'.station_mac.symm.trans inv.station_mac
    have hval : s1.address.val = s.address.val := by
      apply List.ext_getElem (by rw [s1.address.property, s.address.property])
      intro i hi1 hi2
      have hi6 : i < 6 := by rw [s1.address.property] at hi1; exact hi1
      have hv := congrArg (fun v : _root_.Link.Eth.Mac => v[i]'hi6) h1
      simp only [macOf, Vector.getElem_ofFn, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hv
      apply UScalar.eq_of_val_eq
      have hnat := congrArg UInt8.toNat hv
      simp only [_root_.Link.ofWire, UInt8.toNat_ofNat] at hnat
      exact hnat
    exact (Std.Array.eq_iff s1.address s.address).mpr hval
  have hhdr_raw : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (.Now _) := hhdr
  obtain ⟨out', r, hwrap_ok, hout'_len, hdrop14, hhop_list, hr_src, hr_tag, hipv6_enc, hunic_eth⟩ :=
    wrap_v6_extract_eth inv rq a hhop _ hhdr_raw now out hout_ge hout_eq hwrap6 hs1_addr hq1_clk hq1_en
      hq1_pre hm_at
  let t := max s.now.val now.val
  let hop := ip6Of addr
  have hpad_eq : (Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire =
      (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
    rw [pad_map_ofWire, show out'.val.length = out.length from hout'_len]
  let ev_send := _root_.Link.Calls.Ev.send6 t
    ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
    hop r ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)
  have hbuild : ∃ q_mid,
      _root_.Link.Calls.Step c q1 ev_send q_mid ∧
      Machines.Rfc.Runs (fun x => x = q_mid) (_root_.Link.Calls.Step c) es_post q' :=
    wrap_v6_step_join hq1_clk hq1_en inv.bareIp_false hq1_pre.2.2.2 hhop_list hr_src hr_tag
      (by rw [hpad_eq]; exact hipv6_enc) hm_at hunic_eth hrun_post
  obtain ⟨q_mid, hstep_send, hrun_post'⟩ := hbuild
  let es := es_pre ++ [ev_send] ++ es_post
  have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' :=
    runs_append (runs_append hrun_pre (runs_single hstep_send)) hrun_post'
  have hsil_flat : ∀ (xs : List _root_.Link.Calls.Ev), (∀ e ∈ xs, LinkLayerNdCore.SilentAt c t e) →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).down = [] := fun xs hxs =>
    ⟨List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).1),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).2.1),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).2.2.1),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).2.2.2.1)⟩
  obtain ⟨hb_pre, ha_pre, hu_pre, hd_pre⟩ := hsil_flat es_pre hsil_pre
  obtain ⟨hb_post, ha_post, hu_post, hd_post⟩ := hsil_flat es_post hsil_post
  have hs1_now : s1.now.val = t := by
    have hclk_post : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
        (∀ e ∈ xs, LinkLayerNdCore.SilentAt c t e) → qa.arp.clock = t → qb.arp.clock = t := by
      intro qa qb xs hr hxs hca
      induction hr with
      | nil h => subst h; exact hca
      | snoc _ hst ih =>
        have hprev := ih (fun e he => hxs e (List.mem_append_left _ he))
        have hc := step_clock hst
        rcases (hxs _ (List.mem_append_right _ (List.mem_singleton_self _))).2.2.2.2 with hnone | hsome
        · rw [hnone] at hc; exact hc.trans hprev
        · rw [hsome] at hc; exact hc.2
    have hq'_clk := hclk_post q_mid q' es_post hrun_post' hsil_post (step_clock hstep_send).2
    rw [← inv'.clock_eq, hq'_clk]
  refine ⟨s1, out', es, q', hwrap_ok, hout'_len, hdrop14, hrun_all, ?_, ?_, ?_, ?_, ?_,
    by rw [inv'.clock_eq, hs1_now], inv', ?_⟩
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hb_pre, hb_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, ha_pre, ha_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hu_pre, hu_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hd_pre, hd_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · intro e he
    simp only [es, List.mem_append, List.mem_singleton] at he
    rcases he with (h1 | rfl) | h2
    · exact (hsil_pre e h1).2.2.2.2
    · exact Or.inr rfl
    · exact (hsil_post e h2).2.2.2.2
  · intro hcl
    obtain ⟨hnm1, hnod1, hnd1, hm1⟩ := silentAt_runs_preserves_not_overdue hrun_pre hsil_pre
      hcl.1 hcl.2.1 (own_nodup_of_stateInv inv) (owedNsMatchesCache_of_stateInv inv)
    obtain ⟨hnm2, hnod2, hnd2, hm2⟩ := send6_preserves_not_overdue hstep_send hnm1 hnod1 hnd1 hm1
    obtain ⟨hnm3, hnod3, -, -⟩ := silentAt_runs_preserves_not_overdue hrun_post' hsil_post hnm2 hnod2 hnd2 hm2
    exact cleanAt_of_not_overdue inv' (le_of_eq hs1_now) hnm3 hnod3

private theorem stateInv_with_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {d : U64}
    (inv : StateInv c s q) (hdb : dueBound { s with due := d }) :
    StateInv c { s with due := d } q :=
  { inv with due_bound := hdb }

private theorem timers_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q' : _root_.Link.Calls.State} {now : U64}
    (inv' : StateInv c s' q')
    (ht : discovery.Link.timers Mem s now = ok s')
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv' hd).mp rfl
  unfold discovery.Link.timers at ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨p, -, ht⟩ := bind_ok_elim ht
  obtain ⟨n1, -, ht⟩ := bind_ok_elim ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨i33, -, ht⟩ := bind_ok_elim ht
  obtain ⟨i34, hi34, ht⟩ := bind_ok_elim ht
  rw [ok.injEq] at ht
  let s4_pre : ArrayLink := {
    medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
    neighbours := p.2.2.2.2.1, keep_ms := p.2.2.2.2.2.1, nd := { n1 with solicit_at := i33 },
    owed := p.2.2.2.2.2.2.2.1, owed_start := p.2.2.2.2.2.2.2.2.1, owed_len := p.2.2.2.2.2.2.2.2.2.1,
    owed_up := p.2.2.2.2.2.2.2.2.2.2.1, owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.1,
    owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.1, now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  have hnd_eq : s4_pre.nd = s'.nd := by rw [← ht]
  have hdue_eq : s'.due = i34 := by rw [← ht]
  have hown_le : s4_pre.nd.own_len.val ≤ 4 := by rw [hnd_eq]; exact inv'.own_len_le
  obtain ⟨d', hd', -, hwit⟩ := LinkLayerNdCore.next_due_spec s4_pre hown_le
  change discovery.Link.next_due Mem s4_pre = ok i34 at hi34
  rw [hi34, ok.injEq] at hd'; subst hd'
  rw [hdue_eq]
  rcases hwit with h1 | ⟨i, hi, o, ho, htent, -⟩ | ⟨n, hn, hnz, hdl | ⟨hwn, -⟩⟩ | ⟨r, hr, hnz, -⟩
  · rw [h1, hnd_eq]; exact hsol_max
  · rw [hnd_eq] at hi ho; exact absurd htent (hno_tent i hi o ho)
  · rw [hnd_eq] at hn
    obtain ⟨hrc, -⟩ := hall_stale n hn hnz
    have hcf := inv'.cache_fields n hn hnz
    have hdl_val : n.deadline.val = U64.max := by
      rw [hcf.2.2.2.2.2.2.2.2.1]; simp [cacheDeadline, hrc]
    rw [hdl]; exact UScalar.eq_of_val_eq (by rw [hdl_val, u64_max_val])
  · rw [hnd_eq] at hn
    exact absurd (hall_stale n hn hnz).2 hwn
  · rw [hnd_eq] at hr; exact absurd (hno_rtr r hr) hnz

private theorem resolve6_now_eq_of_place_8_all_stale {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hpl : addr ≠ 0#u128 → nd.Nd.place Mem s.nd addr = ok 8#usize)
    (hr : discovery.Link.resolve6_now Mem s s.now addr = ok s')
    (hall_stale : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Stale) :
    s' = s := by
  unfold discovery.Link.resolve6_now at hr
  rw [(LinkLayerNdCore.is_multicast_spec addr).1, Std.bind_ok] at hr
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (addr.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    simp only [hcond, ↓reduceIte, ok.injEq] at hr
    exact hr.symm
  · push Not at hskip
    obtain ⟨hnz, hne1, hnm⟩ := hskip
    have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (addr = 0#u128) = false := decide_eq_false hnz
      have hd1 : decide (addr = 1#u128) = false := decide_eq_false hne1
      have hdm : decide (addr.val / 2 ^ 120 = 0xff) = false := decide_eq_false hnm
      simp only [hd0, hd1, hdm, Bool.or_self]
    have hclen : nd.Nd.cache_len Mem s.nd = ok 8#usize := by
      unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
      congr 1
      exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s.nd.cache.property])
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hpl hnz, hclen, Std.bind_ok] at hr
    have hnot_lt : ¬ (8#usize < 8#usize) := by decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt)] at hr
    obtain ⟨src, -, hr⟩ := bind_ok_elim hr
    by_cases hsrc0 : src = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsrc0), ok.injEq] at hr; exact hr.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsrc0)] at hr
      obtain ⟨ac, hac, hac_v⟩ := LinkLayerNdCore.active_count_spec s.nd
      rw [hac, Std.bind_ok] at hr
      have hac_lt : ac.val < 8 := by rw [hac_v.1]; exact inv.active_count_lt
      obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (by clear * - hac_lt; scalar_tac))
      rw [hac1, Std.bind_ok] at hr
      by_cases hge : ac1 >= 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge), ok.injEq] at hr; exact hr.symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hr
        have hact_lt : activeCount s.nd.cache.val + 1 < 8 := by
          have hnot_ge : ¬ (ac1.val ≥ 8) := fun h => hge h
          have h1v : (1#usize).val = 1 := rfl
          rw [← hac_v.1]; omega
        obtain ⟨v, -, hr⟩ := bind_ok_elim hr
        by_cases hv8 : v = 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hv8), ok.injEq] at hr; exact hr.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hv8)] at hr
          obtain ⟨b1, -, hr⟩ := bind_ok_elim hr
          let router : nd.IsRouter := if b1 then .Yes else .No
          have hrt : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
            dsimp only [router]; split_ifs <;> rfl
          rw [hrt, Std.bind_ok] at hr
          let after1 : Option nd.Entry :=
            some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
          have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
            dsimp only [after1, acts]; unfold nd.nud_step nd.soliciting
            simp [nd.NO_NEIGHBOUR6, nd.NO_ACTIONS, Std.bind_ok]
          rw [hnud, Std.bind_ok] at hr
          change discovery.Link.apply6 Mem s s.now addr after1 acts discovery.Confirmed.No = ok s' at hr
          have hno_cache : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
            intro nb hnb ha
            obtain ⟨pl, hpl', -, -, -, hpl_ne⟩ := LinkLayerNdCore.place_spec s.nd addr
            rw [hpl hnz, ok.injEq] at hpl'; subst hpl'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
            exact hpl_ne hnz j hj8 _ (List.getElem?_eq_getElem hj) ha
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
          obtain ⟨s_ap, -, -, hap_ok, -, hap_post, -, -, -⟩ :=
            LinkLayerNdCore.apply6_spec inv addr after1 acts discovery.Confirmed.No m hm hnz hnm
              (fun _ _ _ => hne1)
              ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by cases h⟩
              (fun _ _ _ _ h => by cases h)
              (fun h => by simp [acts, nd.NO_ACTIONS] at h)
              (fun _ _ _ _ => hact_lt)
              (fun _ nb hnb ha => absurd ha (hno_cache nb hnb))
          rw [hr, ok.injEq] at hap_ok; subst hap_ok
          obtain ⟨nb', hnb'_m, hnb'_a⟩ := hap_post.2.2.2.2.2.1 _ rfl
          obtain ⟨en, hen, hnb'_e, -⟩ := hap_post.2.2.2.1 nb' hnb'_m hnb'_a
          dsimp only [after1] at hen; cases hen
          have hst := hall_stale nb' hnb'_m (by rw [hnb'_a]; exact hnz)
          rw [hnb'_e] at hst; cases hst

private theorem prune_owed_loop0_eq_of_all_stale {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {sa sb : ArrayLink} {qa : _root_.Link.Calls.State} (inv_a : StateInv c sa qa)
      (k : Usize), k.val ≤ sa.owed_len.val → sa.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem sa sa.now 8#usize k = ok
        (sb.medium, sb.address, sb.addresses, sb.addresses_len,
         sb.neighbours, sb.keep_ms, sb.nd, sb.owed, sb.owed_start,
         sb.owed_len, sb.owed_up, sb.owed_up_start, sb.owed_up_len,
         sb.now, sb.due, sb.unheld_since, sb.arp_due) →
      (∀ n ∈ sb.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Stale) →
      sb = sa := by
  intro m; induction m with
  | zero =>
    intro sa sb qa inv_a k hk hm hloop _
    have hge : ¬ (k < sa.owed_len) := fun h => by have : k.val < sa.owed_len.val := h; omega
    rw [discovery.Link.prune_owed_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hloop
    cases sa; cases sb
    simp only [Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hloop
    rfl
  | succ m ih =>
    intro sa sb qa inv_a k hk hm hloop hall_stale
    have hk_lt : k.val < sa.owed_len.val := by omega
    have hlt : k < sa.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv_a.owed_len_le; omega
    have hloop_u := hloop
    rw [discovery.Link.prune_owed_loop0, ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop_u
    obtain ⟨idx, hidx, hidx_lt⟩ : ∃ idx : Usize, ring_at sa.owed_start k 8#usize = ok idx ∧ idx.val < 8 := by
      unfold ring_at
      have hst_lt := inv_a.owed_start_lt
      obtain ⟨s_add, hs_add, hs_addv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := sa.owed_start) (y := k) (by clear * - hst_lt hk8; scalar_tac))
      rw [hs_add, Std.bind_ok]
      by_cases hc : s_add >= 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hge8 : 8 ≤ s_add.val := hc
        have h8v : (8#usize).val = 8 := rfl
        obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s_add) (y := 8#usize) (by omega))
        exact ⟨d, hd, by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have hlt8 : s_add.val < 8 := by have : ¬ (8 ≤ s_add.val) := fun h => hc h; omega
        exact ⟨s_add, rfl, hlt8⟩
    rw [hidx, Std.bind_ok] at hloop_u
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hloop_u
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sa.owed.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, sa.owed.property]; exact hidx_lt))
    rw [hitem, Std.bind_ok] at hloop_u
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by clear * - hk8; scalar_tac))
    have hk1_val : k1.val = k.val + 1 := by have h1v : (1#usize).val = 1 := rfl; omega
    cases item with
    | Arp a =>
      simp only [Std.bind_ok, hk1] at hloop_u
      exact ih inv_a k1 (by omega) (by omega) hloop_u hall_stale
    | Nd out =>
      dsimp only at hloop_u
      obtain ⟨oen, hoen, hoen_eq⟩ := LinkLayerNdCore.entry_eq_cache inv_a out.destination
      rw [hoen, Std.bind_ok] at hloop_u
      by_cases hcond : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hloop_u
        obtain ⟨sa1, -, qa1, hr6, -, -, hnow1, -, -, holen1, -, -, inv_a1⟩ :=
          LinkLayerNdCore.resolve6_now_spec inv_a out.destination
        rw [hr6, Std.bind_ok, hk1, Std.bind_ok] at hloop_u
        have hsb_sa1 : sb = sa1 :=
          ih inv_a1 k1 (by rw [holen1]; omega) (by rw [holen1]; omega) (by rw [hnow1]; exact hloop_u) hall_stale
        have hoen_none : oen = none := by
          simp only [Bool.and_eq_true] at hcond
          cases oen with
          | none => rfl
          | some _ => simp [core.option.Option.is_none] at hcond
        have hpl8 : out.destination ≠ 0#u128 → nd.Nd.place Mem sa.nd out.destination = ok 8#usize := by
          intro hnz
          obtain ⟨pl, hpl_ok, hpl_le, -, hpl_lt, hpl_ne⟩ := LinkLayerNdCore.place_spec sa.nd out.destination
          have hpl_eq8 : pl.val = 8 := by
            by_contra hne8
            have hlt8 : pl.val < 8 := by omega
            have hcf := LinkLayerNdCore.cache_find_iff_place sa.nd out.destination pl hpl_le
              (fun h => absurd h hnz) hpl_lt hpl_ne
            rw [ite_eq_left_of_eq_true _ _ (eq_true hlt8)] at hcf
            obtain ⟨-, nb', hnb', -⟩ := hpl_lt hlt8
            have hq_c := inv_a.cache_eq (ip6Of out.destination)
            rw [hcf, hnb'] at hq_c
            rw [hoen_none] at hoen_eq
            rw [← hoen_eq] at hq_c; cases hq_c
          rw [UScalar.eq_of_val_eq (by exact hpl_eq8 : pl.val = (8#usize).val)] at hpl_ok
          exact hpl_ok
        have hsa1_sa : sa1 = sa :=
          resolve6_now_eq_of_place_8_all_stale inv_a out.destination hpl8 hr6 (hsb_sa1 ▸ hall_stale)
        exact hsb_sa1.trans hsa1_sa
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok, hk1, Std.bind_ok] at hloop_u
        exact ih inv_a k1 (by omega) (by omega) hloop_u hall_stale

private theorem prune_owed_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hge : s'.due.val ≤ s'.now.val)
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  unfold discovery.Link.prune_owed at hpr
  obtain ⟨s1, q1, hs1_exec, hnow1, inv1, htm_or_lt⟩ : ∃ s1 q1,
      (if s.now >= s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧
      (discovery.Link.timers Mem s s.now = ok s1 ∨ s1.now.val < s1.due.val) := by
    by_cases hgd : s.now >= s.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)]
      obtain ⟨s1, -, q1, htm, -, -, hnow1, -, -, inv1⟩ := LinkLayerNdCore.timers_spec inv hgd
      exact ⟨s1, q1, htm, hnow1, inv1, Or.inl htm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)]
      have hlt : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := fun h => hgd h; omega
      exact ⟨s, q, rfl, rfl, inv, Or.inr hlt⟩
  rw [hs1_exec, Std.bind_ok] at hpr
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq, -, hnoexp2, -, inv2⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  rw [← hnow1, hexp, Std.bind_ok] at hpr
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hpr
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s2.owed.property])
  rw [hlen8] at hpr
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  obtain ⟨s3, -, q3, hloop0, -, -, hs3_now, hs3_ow, hs3_ost, hs3_olen, hloop0_f, inv3⟩ :=
    LinkLayerNdCore.prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  rw [← hs2_now, hloop0, Std.bind_ok] at hpr
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_ost, hs3_olen, hs3_now, hs2_now]; exact hnoexp2
  have hmax_cache3 : s3.due = core.num.U64.MAX →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax out hout hne_all
    obtain ⟨hs3_s2, hhit⟩ := hloop0_f.2.2.2.2.2.2.2.2.2 hmax
    rw [hs3_s2] at hout ⊢
    exact hhit out (by simpa using hout) hne_all
  obtain ⟨s4, -, q4, hloop1, -, -, hs4_eq, -, -, -, -, inv4⟩ :=
    LinkLayerNdCore.prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by simp)
      hnoexp3 hmax_cache3 (by intro _ h; simp at h)
  change (do
    let p ← discovery.Link.prune_owed_loop1 Mem s3 8#usize 0#usize
    ok { medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
         neighbours := p.2.2.2.2.1, keep_ms := p.2.2.2.2.2.1, nd := p.2.2.2.2.2.2.1,
         owed := p.2.2.2.2.2.2.2.1, owed_start := p.2.2.2.2.2.2.2.2.1,
         owed_len := p.2.2.2.2.2.2.2.2.2.1, owed_up := p.2.2.2.2.2.2.2.2.2.2.1,
         owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.1, owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.1,
         now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }) = ok s' at hpr
  rw [hloop1, Std.bind_ok, ok.injEq] at hpr
  have hs4_eq_s' : s4 = s' := hpr
  subst hs4_eq_s'
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv4 hd).mp rfl
  have hs'_nd3 : s4.nd = s3.nd := by rw [hs4_eq]
  have hs'_due3 : s4.due = s3.due := by rw [hs4_eq]
  have hs'_now3 : s4.now = s3.now := by rw [hs4_eq]
  have hs3_eq_s2 : s3 = s2 :=
    prune_owed_loop0_eq_of_all_stale s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
      hloop0 (fun n hn hnz => (hall_stale n (hs'_nd3 ▸ hn) hnz).1)
  have hs'_nd1 : s4.nd = s1.nd := by rw [hs'_nd3, hs3_eq_s2, hs2_eq]
  have hs'_due1 : s4.due = s1.due := by rw [hs'_due3, hs3_eq_s2, hs2_eq]
  have hs'_now1 : s4.now = s1.now := by rw [hs'_now3, hs3_eq_s2, hs2_eq]
  rcases htm_or_lt with htm | hlt
  · obtain ⟨d1, hd1, -, -⟩ := LinkLayerNdCore.next_due_spec s1 inv1.own_len_le
    have hd1_max : d1 = core.num.U64.MAX :=
      (LinkLayerNdCore.next_due_eq_max_iff inv1 hd1).mpr
        ⟨hs'_nd1 ▸ hsol_max, hs'_nd1 ▸ hno_tent, hs'_nd1 ▸ hall_stale, hs'_nd1 ▸ hno_rtr⟩
    rw [hs'_due1]
    exact timers_due_max_of_next_due_max inv1 htm (hd1_max ▸ hd1)
  · rw [hs'_due1, hs'_now1] at hge; omega

/-! ## Section 3: Modular `TopDeps` bundle (remaining bridge & wake-progress interfaces) -/

/-- Remaining sibling-module theorems (`LinkLayerWakeProgress` and `LinkLayerNdBridge`) required
to instantiate `MeetsRfc` on `ArrayLink`. All 13 already-built fields from `LinkLayerProgress`,
`LinkLayerNdWire`, and `LinkLayerNdCore` (including IPv6 `wrap` via `wrap_v6_full`) are
discharged directly in this module, and all `SolicitAtInv` preservation for the 6 ND bridge
operations is proved directly in this module. -/
structure TopDeps (c : _root_.Link.Calls.Config) : Type where
  -- 1. From `LinkLayerWakeProgress` (rank + wake progress + quiet non-overdue)
  rank : ArrayLink → Nat
  rank_advance_le : ∀ (s : ArrayLink) (now' : U64),
    s.now.val ≤ now'.val → rank { s with now := now' } ≤ rank s
  rank_next_due_le : ∀ {s : ArrayLink} {d : U64},
    s.nd.own_len.val ≤ 4 → discovery.Link.next_due Mem s = ok d → rank { s with due := d } ≤ rank s
  rank_request_header_none_le : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} {s' : ArrayLink},
    StateInv c s q → fictionet_layer_link.Link.request_header Mem s = ok (none, s') →
    rank s' ≤ rank s
  prepare_none_not_overdue : ∀ {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} (now : U64),
    StateInv c s q →
    StateInv c s' q' →
    linkLayer.prepare s now = ok (none, s') →
    CleanAt c s' q' s'.now.val →
    CleanAt c s' q' (s'.now.val + 1)
  wake_step_progress : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} (now : U64)
    (s' s'' : ArrayLink) (w : U64),
    StateInv c s q → SolicitAtInv s →
    linkLayer.prepare s now = ok (none, s') →
    linkTakes.pull s' now = ok (.Nothing, s'') →
    linkLayer.wake s' = ok w → w.val ≠ U64.max → max s.now.val now.val < U64.max / 2 →
    max s.now.val now.val < w.val ∧
      ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
            linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
          rank s3 < rank s')
  -- 2. From `LinkLayerNdBridge` (6 pure `StateInv` + `CleanAt` specs)
  request_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (rq : fictionet_interface_packets.AddressRequest),
    ∃ s' es q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.request (readAddressRequest rq)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  confirm6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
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
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  timers_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    s.due.val ≤ s.now.val →
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      rank s' ≤ rank s
  prune_owed_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      ((∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve) → rank s' ≤ rank s) ∧
      -- Post-prune invariants on surviving `owed` entries:
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val ≤ t0.val + 1000) ∧
        (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX → out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination))
  resolve6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (addr : U128),
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧
      -- `header .Later` Busy/wake guarantee for IPv6:
      ∀ (a : Std.Array U8 16#usize), addr = core.num.U128.from_be_bytes a →
      ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7 ∧
        addr ≠ 1#u128) ∨
       (Link.destination Mem s (.V6 a) = ok none ∧
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true)))) →
      ((∃ s₀, linkLayer.prepare s₀ s.now = ok (none, s)) ∨
       (Link.stale_would_fill_active Mem s' (.V6 a) = ok true ∧ activeCount s'.nd.cache.val = 7) ∨
       Link.destination Mem s' (.V6 a) = ok none) →
      Machines.Calls.Busy linkTakes s' s'.now ∧
      ∀ s'', linkLayer.prepare s' s'.now = ok (none, s'') →
        ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max
  arrive_dispatch_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)),
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      StateInv c s' q' ∧
      s'.now.val = max s.now.val now.val ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) ∧
      ((es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = (match a with | .Up x => [readToIp x] | _ => [])) ∨
       (a = .Done ∧ Machines.Calls.OwesPrepare linkTakes s now ∧
        (_root_.Link.Calls.rfc c).controlOnly [] (.frame (below.bytes.val.map _root_.Link.ofWire)) ∧
        es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = []))

/-! ## Section 4: Proofs of all 8 `MeetsRfc` fields from `TopDeps` -/

/-- Helper: given any timed step `(s, q) → (s', q')` via `es` with `q'.arp.clock = max s.now.val now.val`,
append `flush_expired_clean` to produce `TopRel c s' (l ++ es_all) (h ++ xs)`, `At`, and `OnTime`. -/
theorem finish_topRel {c : _root_.Link.Calls.Config}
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
    (inv' : StateInv c s' q') (hsol' : SolicitAtInv s')
    (hclk_eq : q'.arp.clock = max s.now.val now.val)
    (hclean : CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) :
    ∃ es_all q_fin,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_all q_fin ∧
      TopRel c s' (l ++ es_all) (h ++ xs) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_all ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_all
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      StateInv c s' q_fin ∧ SolicitAtInv s' ∧
      (∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2 + c.station.timeout) ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q_fin (max s.now.val now.val)) := by
  obtain ⟨esf, qf, hrunf, hsilf, hclkf, invf, hfreshf, hcleanf⟩ := flush_expired_clean inv'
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
    exact onTime_of_cleanAt hrun hrun_all inv invf (le_max_left _ _)
      (by rw [hclkf, hclk_eq]) hclean_all
  exact ⟨es ++ esf, qf, hrun_all,
    ⟨qf, runs_append hrun hrun_all, hkept_all, invf, hsol', hfreshf⟩,
    hat_all, hon_all, invf, hsol', hfreshf, hclean_all⟩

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
  intro run
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at run
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at run
  split at run
  · rw [ok.injEq, Prod.mk.injEq] at run
    cases run.1
  · unfold Link.pull_owed at run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    split at run
    · rw [ok.injEq, Prod.mk.injEq] at run
      cases run.1
    · obtain ⟨item, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      cases item with
      | Address _ | Parameters _ =>
        rw [ok.injEq, Prod.mk.injEq] at run
        cases run.1
      | Unreachable _ | Unreachable4 _ =>
        obtain ⟨_, _, run⟩ := bind_ok_elim run
        obtain ⟨_, _, run⟩ := bind_ok_elim run
        rw [ok.injEq, Prod.mk.injEq] at run
        cases run.1

private theorem pull_scan_arp {c : _root_.Link.Calls.Config}
    {swept : ArrayLink} {sweptState : _root_.Link.Calls.State} {now1 : U64}
    (sweptInv : StateInv c swept sweptState) (sweptSolicit : SolicitAtInv swept)
    (sweptClock : swept.now = now1) :
  ∃ s2 arpEvents q2,
    (if now1 ≥ swept.arp_due then Link.fail_due_arp Mem swept now1 else ok swept) = ok s2 ∧
    Machines.Rfc.Runs (fun x => x = sweptState) (_root_.Link.Calls.Step c) arpEvents q2 ∧
    (∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
      (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
      (_root_.Link.Calls.rfc c).down e = [] ∧
      ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
    StateInv c s2 q2 ∧ SolicitAtInv s2 ∧ s2.now = now1 ∧
    (CleanAt c swept sweptState now1.val → CleanAt c s2 q2 now1.val) ∧
    (s2.owed_up_len = 0#usize → s2 = swept) := by
  by_cases due : now1 ≥ swept.arp_due
  · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept now1
      sweptInv.owed_up_start_lt sweptInv.owed_up_len_le
    obtain ⟨events, next, run, silent, valid, frame, stable⟩ :=
      arp_failure_scan_runs trace sweptInv sweptClock
    have clock : scanned.now = now1 := by rw [frame]; exact sweptClock
    have solicit : SolicitAtInv scanned := by rw [frame]; exact sweptSolicit
    refine ⟨scanned, events, next, by rw [ite_eq_left due]; exact read,
      run, silent, valid, solicit, clock, ?_, ?_⟩
    · intro clean
      have nd := stable clean.1 clean.2.1
      exact cleanAt_of_not_overdue valid (le_of_eq (congrArg UScalar.val clock))
        (by rw [nd]; exact clean.1) (by rw [nd]; exact clean.2.1)
    · intro empty
      apply (LinkLayerWakeProgress.arp_scan_keeps_upper_queue trace).2.2
      rw [empty]
      rfl
  · exact ⟨swept, [], sweptState, by rw [ite_eq_right due], .nil rfl, by simp, sweptInv,
      sweptSolicit, sweptClock, id, fun _ => rfl⟩

/-- `pull_owed` executes cleanly, pops `owed_up` when non-empty (emitting `Step.up`), and preserves
`StateInv`, `SolicitAtInv`, and `CleanAt`. -/
theorem pull_owed_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (now : U64) :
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
      StateInv c s' q' ∧ SolicitAtInv s' ∧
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
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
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
  obtain ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv, sweptSolicit, sweptClean, sweptClock, sweptRank⟩ :
      ∃ swept tickEvents sweptState,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok swept ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) tickEvents sweptState ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ tickEvents, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c swept sweptState ∧ SolicitAtInv swept ∧
        (CleanAt c s1 q1 now1.val → CleanAt c swept sweptState now1.val) ∧
        swept.now = now1 ∧
        deps.rank swept ≤ deps.rank s1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv, hcl2,
        hs2n, -, -, -, -, -, -, hrk2⟩ := deps.timers_spec inv1 hge
      exact ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv,
        (timers_now_solicit htm).2 hsol1, hcl2, hs2n, hrk2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl, le_refl _⟩
  obtain ⟨s2, arpEvents, q2, scanRead, scanRun, quiet, inv2, hsol2, hs2_now, scanClean, unchanged⟩ :=
    pull_scan_arp sweptInv sweptSolicit sweptClock
  let es2 := tickEvents ++ arpEvents
  have hrun2 := runs_append tickRun scanRun
  have hb2 : es2.flatMap (_root_.Link.Calls.rfc c).below = [] := by
    rw [List.flatMap_append, tickBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).1), List.nil_append]
  have ha2 : es2.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    rw [List.flatMap_append, tickAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.1), List.nil_append]
  have hu2 : es2.flatMap (_root_.Link.Calls.rfc c).up = [] := by
    rw [List.flatMap_append, tickUp, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.2.1), List.nil_append]
  have hd2 : es2.flatMap (_root_.Link.Calls.rfc c).down = [] := by
    rw [List.flatMap_append, tickDown, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.2.2.1), List.nil_append]
  have ht2 : ∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some now1.val := by
    intro e member
    rcases List.mem_append.mp member with ticked | scanned
    · exact tickTime e ticked
    · exact (quiet e scanned).2.2.2.2
  have hclean2 := scanClean ∘ sweptClean
  have hrank_le (empty : s2.owed_up_len = 0#usize) : deps.rank s2 ≤ deps.rank s := by
    rw [unchanged empty]
    exact sweptRank.trans (deps.rank_advance_le s now1 hle)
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
           ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable { next_hop := .V6 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Unreachable4 hop => do
           let a ← lift (core.num.U32.to_be_bytes hop)
           let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
           ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable { next_hop := .V4 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })) := by
    unfold fictionet_layer_link.Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only [s1] at htm
    rw [htm, Std.bind_ok]
    change (do
      let self3 ← (if now1 ≥ swept.arp_due then Link.fail_due_arp Mem swept now1 else ok swept)
      _) = _
    rw [scanRead]
    simp only [Std.bind_ok, bind_tc_ok]
    rfl
  by_cases h0 : s2.owed_up_len = 0#usize
  · refine ⟨.Nothing, s2, .tick now1.val :: es2, q2, ?_, Or.inl rfl,
      runs_append hrun1 (show Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 from hrun2),
      by simp only [List.flatMap_cons, hb2]; rfl,
      by simp only [List.flatMap_cons, ha2]; rfl,
      by simp only [List.flatMap_cons, hu2]; rfl,
      by simp only [List.flatMap_cons, hd2]; rfl,
      ?_, inv2, hsol2,
      by rw [hs2_now, hnow1_val],
      fun hcl => by rw [← hnow1_val]; exact hclean2 (hclean1 hcl), fun _ => hrank_le h0⟩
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
    have hsol3 : SolicitAtInv s3 := hsol2
    have hclean3 : CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val := by
      intro hcl
      obtain ⟨hnm, hnod, lv, hp, hl⟩ := hcl
      exact ⟨hnm, hnod, lv, hp, hl.imp fun _ _ h =>
        by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q3] using h⟩
    have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        ((.tick now1.val :: es2) ++ [.up (readOwedUp item)]) q3 :=
      runs_append (runs_append hrun1 hrun2) (runs_single hstep3)
    cases hitem_case : item with
    | Address rep =>
      refine ⟨.Up (.Address rep), s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3,
        ?_, Or.inr ⟨.Address rep, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hsol3,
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
        ?_, Or.inr ⟨.Parameters par, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hsol3,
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
        ?_, Or.inr ⟨x, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hsol3,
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

    | Unreachable4 hop =>
      obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok sl :=
        ⟨EMPTY_PACKET.to_slice, rfl⟩
      let x : fictionet_interface_packets.ToIp (Slice U8) :=
        .Unreachable { next_hop := .V4 (core.num.U32.to_be_bytes hop), packet := sl }
      have hread_x : readToIp x = readOwedUp item := by
        simp only [x, hitem_case, readToIp, readOwedUp, readAddress]
        congr 1
        exact to_be_bytes4_eq hop
      refine ⟨.Up x, s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3,
        ?_, Or.inr ⟨x, rfl⟩, hrun_all, ?_, ?_, ?_, ?_, ?_, inv3, hsol3,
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
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv, hsol, hfresh⟩,
      by simp [Machines.Rfc.At], fun hrec => by simpa using hrec, fun _ hc => by cases hc⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
  · obtain ⟨p, s', es, q', hpo, hp_cases, hrun_es, hb, ha, hu, hd, htime, inv', hsol', hs'_now, hclean, -⟩ :=
      pull_owed_spec deps inv hsol now
    have hpull : linkTakes.pull s now = ok (p, s') := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
      exact hpo
    have hclk_q' : q'.arp.clock = max s.now.val now.val := by
      rw [inv'.clock_eq, hs'_now]
    obtain ⟨es_all, qf, hrun_all, hrel', hat, hon, invf, hsolf, hfreshf, -⟩ :=
      finish_topRel hrun hkept inv hrun_es
        (xs := Machines.Calls.pulled p)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using hb)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using ha)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases hp_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' hclk_q' hclean
    refine ⟨p, s', es_all, hpull, hrel', hat, hon, ?_⟩
    intro x hp_up why _
    subst hp_up
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, hfresh_r⟩ := hrel'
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
      exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r (le_max_left _ _)
        (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
    exact ⟨s', [.station .taken], href,
      ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, hfresh_r⟩,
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
       (a = .Done ∧ Machines.Calls.OwesPrepare linkTakes s now ∧
        (_root_.Link.Calls.rfc c).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, TopRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
  obtain ⟨a, s', es, q', harr, ha_cases, hrun_es, ha, hd, htime, inv', hnow_eq, hclean, hbranch⟩ :=
    deps.arrive_dispatch_spec inv now below
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv harr inv.medium hsol
  have hhands : Machines.Calls.Hands (fun _ _ => True) below a := by cases a <;> trivial
  have hclk_q' : q'.arp.clock = max s.now.val now.val := by
    rw [inv'.clock_eq, hnow_eq]
  refine ⟨a, s', harr, hhands, ?_⟩
  rcases hbranch with ⟨hb, hu⟩ | ⟨rfl, howes, hctrl, hb, hu⟩
  · left
    obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel hrun hkept inv hrun_es
        (xs := .below below :: Machines.Calls.answer a)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using ha)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases ha_cases with rfl | ⟨x, rfl⟩ <;> (rw [hd]; exact .nil))
        htime inv' hsol' hclk_q' hclean
    refine ⟨es_all, hrel', hat, hon, ?_, ?_⟩
    · intro hheld; rcases ha_cases with h | ⟨_, h⟩ <;> rw [h] at hheld <;> cases hheld
    · intro x ha_up why _
      subst ha_up
      obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, hfresh_r⟩ := hrel'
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
        exact onTime_of_cleanAt hrun_r hrun_t inv_r inv_r (le_max_left _ _)
          (by rw [inv_r.clock_eq]; exact le_max_left _ _) id
      exact ⟨s', [.station .taken], href,
        ⟨q_r, runs_append hrun_r hrun_t, hkept'', inv_r, hsol_r, hfresh_r⟩,
        at_of_time_eq (by simp [htt]), hon'⟩
  · right
    obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel hrun hkept inv hrun_es
        (xs := [.offered below])
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using ha)
        (by rw [hu]; exact .nil)
        (by rw [hd]; exact .nil)
        htime inv' hsol' hclk_q' hclean
    exact ⟨rfl, howes, hctrl, es_all, hrel', hat, hon⟩

/-- `MeetsRfc.call` for `ArrayLink` (all 5 `LinkCall` constructors). -/
theorem link_call_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (call : fictionet_interface_packets.LinkCall)
    (hadm : linkApi.admits s call) (hrel : TopRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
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
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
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
  cases call with
  | Address4 rq =>
    obtain ⟨s2, q2, haddr4, hstep2, inv2⟩ := address4_spec inv1 rq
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
          change (if s1.addresses_len < s1.addresses.to_slice.len then do let places1 ← s1.addresses.to_slice.update s1.addresses_len a; let i1 ← s1.addresses_len + 1#usize; let i2 ← fictionet_layer_link.Link.next_arp Mem { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1 }; ok { s1 with addresses := arrayMutBack s1.addresses places1, addresses_len := i1, arp_due := i2 } else ok { s1 with addresses := arrayMutBack s1.addresses s1.addresses.to_slice }) = ok s2 at haddr4
          by_cases hlt4 : s1.addresses_len.val < 4
          · have hlt : s1.addresses_len < s1.addresses.to_slice.len := by
              simp [Slice.len, Slice.length, Array.val_to_slice, s1.addresses.property]; scalar_tac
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
          · have hnot_lt : ¬ (s1.addresses_len < s1.addresses.to_slice.len) := by
              intro h
              have h4 : s1.addresses.to_slice.len.val = 4 := by
                simp [Slice.len, Slice.length, Array.val_to_slice, s1.addresses.property]
              have hlt : s1.addresses_len.val < s1.addresses.to_slice.len.val := h
              omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), ok.injEq] at haddr4; subst haddr4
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
    have hsol2 : SolicitAtInv s2 := solicitAtInv_of_rsFields (congrArg rsFields hs2_fields.1) hsol1
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv2 hsol2 (by rw [hq2_nd.2]; exact hnow1_val)
        (fun hcl => by
          have hcl1 := hclean1 hcl
          rw [← hnow1_val]
          exact cleanAt_of_nd_eq hcl1 (by rw [hq2_nd.2])
            (by rw [hq2_nd.1]; exact nd_with_missed_false hcl1.1)
            (by rw [hq2_nd.1]; exact hcl1.1) hs2_fields.2.2.1
            (by rw [hs2_fields.2.2.2.1, hs2_fields.2.2.2.2.1, hs2_fields.2.2.2.2.2]))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Address rq =>
    obtain ⟨s2, es2, q2, hreq, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2⟩ :=
      deps.request_spec inv1 rq
    have hsol2 : SolicitAtInv s2 := request_preserves_solicitAtInv hreq hsol1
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
      finish_topRel hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hsol2 hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Confirm cf =>
    obtain ⟨s2, es2, q2, hcf, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2⟩ :=
      deps.confirm6_spec inv1 cf
    have hsol2 : SolicitAtInv s2 := solicitAtInv_of_rsFields (confirm6_rs_eq hcf) hsol1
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
      finish_topRel hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by rw [show es = [.tick now1.val] ++ es2 from rfl, List.flatMap_append, hu2]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hsol2 hclk_q2
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨.Done, s2, es_all, hcall, hrel', hat, hon⟩
  | Report addr =>
    obtain ⟨rep, hrep, hrep_eq⟩ := LinkLayerNdCore.report_spec inv1 addr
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
        finish_topRel hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Unreported, s1, es_all, hcall, hrel', hat, hon⟩
    | some r =>
      have hcall : linkApi.call s now (.Report addr) = ok (.Reported r, s1) := by
        change fictionet_layer_link.Link.call Mem s now (.Report addr) = _
        unfold fictionet_layer_link.Link.call
        rw [advance_spec, Std.bind_ok]
        change (do let o ← discovery.Link.report Mem s1 addr; match o with | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1) | some r => ok (fictionet_interface_packets.LinkAnswer.Reported r, s1)) = _
        rw [hrep, bind_tc_ok, hrep_c]
      obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
        finish_topRel hrun hkept inv hrun_es (now := now)
          (xs := [.above (.call (.Report addr)), .up (.answer (.Reported r))])
          (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
          (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hrep_c, linkReading, readLinkAnswer])
          (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          htime_es inv1 hsol1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
      exact ⟨.Reported r, s1, es_all, hcall, hrel', hat, hon⟩
  | Parameters =>
    obtain ⟨p, hp, hp_eq⟩ := LinkLayerNdCore.parameters_spec inv1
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
      finish_topRel hrun hkept inv hrun_es (now := now)
        (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
        (by simp [es, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [es, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkCall])
        (by simp [es, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readLinkAnswer])
        (by simp [es, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
            · simp at he'; subst he'; exact Or.inl rfl)
        inv1 hsol1 hnow1_val (fun hcl => by rw [← hnow1_val]; exact hclean1 hcl)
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
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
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
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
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
    have hsol2 : SolicitAtInv s2 := by rw [hs2_f]; exact hsol1
    obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
      finish_topRel hrun hkept inv hrun1 (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        inv2 hsol2 hnow1_val
        (fun hcl => by rw [← hnow1_val, hs2_f]; exact hclean1 hcl)
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩
  | V6 a =>
    let addr := core.num.U128.from_be_bytes a
    obtain ⟨s2, es2, q2, hres6, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2, hs2_now, -⟩ :=
      deps.resolve6_spec inv1 addr
    have hsol2 : SolicitAtInv s2 := (resolve6_now_solicit hres6).2 hsol1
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
      finish_topRel hrun hkept inv hrun_es (now := now) (xs := [])
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hb2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, ha2]; rfl)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hu2, List.nil_append, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp]; exact .nil)
        (by simp only [es, List.flatMap_append, List.flatMap_cons, hd2, List.nil_append, Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown]; exact .nil)
        htime_es inv2 hsol2 (by rw [inv2.clock_eq, hs2_now, hnow1_val])
        (fun hcl => by rw [← hnow1_val]; exact hcl2 (hclean1 hcl))
    exact ⟨s2, es_all, hwant, by simpa using hrel', hat, hon⟩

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
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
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
      exact onTime_of_cleanAt hrun hrun_es inv inv (le_max_left _ _)
        (by rw [inv.clock_eq]; exact le_max_left _ _) id
    exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, hfresh⟩,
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
        exact onTime_of_cleanAt hrun hrun_es inv inv (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨s, out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
        ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, hfresh⟩,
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
      by_cases hcond1 : s1.addresses_len.val > 0 ∨
          ∃ u : U64, s1.unheld_since = .At u ∧ s1.now.val < u.val + s1.keep_ms.val
      · have hnot1 : ∀ n ∈ s1.neighbours.val, n.address = core.num.U32.from_be_bytes a →
            ¬ (n.kept = .Resolved ∧ s1.now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_ok, hres4', hs'_f, inv', -⟩ := resolve4_spec inv1 (core.num.U32.from_be_bytes a)
        rw [hres4, ok.injEq] at hres4'; subst hres4'
        obtain ⟨harp_lt, hpost⟩ := resolve4_busy_post inv1 (core.num.U32.from_be_bytes a)
          hcond1 hne_max hne_14 hnot1 hres4
        have hwake_of_arp : ∀ (st : ArrayLink), st.owed_start.val < 8 → st.owed_len.val ≤ 8 →
            st.arp_due.val < U64.max → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st hst hln hlt
          obtain ⟨off, w, -, hw, -, hw_eq, -⟩ := LinkLayerProgress.wake_eval st hst hln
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
        obtain ⟨s2, q2, htm, inv2, h2_arp⟩ : ∃ s2 q2,
            (if s'.now >= s'.due then discovery.Link.timers Mem s' s'.now else ok s') = ok s2 ∧
            StateInv c s2 q2 ∧
            (s2.now = s'.now ∧ s2.addresses_len = s'.addresses_len ∧
             s2.neighbours = s'.neighbours ∧ s2.unheld_since = s'.unheld_since ∧
             s2.keep_ms = s'.keep_ms ∧ s2.arp_due = s'.arp_due) := by
          by_cases hge : s'.now >= s'.due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
            obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, h1, h2, h3, h4, h5, h6, -, -⟩ :=
              deps.timers_spec inv' hge
            exact ⟨s2, q2, htm, inv2, h1, h2, h3, h4, h5, h6⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
            exact ⟨s', q.at now1.val, rfl, inv', rfl, rfl, rfl, rfl, rfl, rfl⟩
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
            obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, h1, h2, h3, h4, h5, h6, -, -, -⟩ :=
              deps.prune_owed_spec inv2
            exact ⟨s3, q3, hpr, inv3, h1, h2.trans h2_arp.2.1,
              h3.trans h2_arp.2.2.1, h4.trans h2_arp.2.2.2.1,
              h5.trans h2_arp.2.2.2.2.1, h6.trans h2_arp.2.2.2.2.2⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos_o)]
            exact ⟨s2, q2, rfl, inv2, h2_arp⟩
        rw [hpr, Std.bind_ok] at hprep
        obtain ⟨ready, hready, -, -, -⟩ := LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
        rw [hready, Std.bind_ok] at hprep
        obtain ⟨s3d, inv3d, h3d_arp, hreq_or_lt⟩ : ∃ s3d, StateInv c s3d q3 ∧
            (s3d.now = s'.now ∧ s3d.addresses_len = s'.addresses_len ∧
              s3d.neighbours = s'.neighbours ∧ s3d.unheld_since = s'.unheld_since ∧
              s3d.keep_ms = s'.keep_ms ∧ s3d.arp_due = s'.arp_due) ∧
            (if s'.now < s3d.arp_due then ok (none, s3d)
              else fictionet_layer_link.Link.request_header Mem s3d) = ok (none, s'') := by
          by_cases hreq_eq : ready = s3.owed_len
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep
            by_cases hgd : s'.now >= s3.due
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)] at hprep
              obtain ⟨len, -, -, -, -, -, -, -, -, hrl, -, -, -, -, -, -⟩ :=
                LinkLayerNdWire.nd_ready_len_spec s3 s'.now inv3.own_len_le
              rw [hrl, Std.bind_ok] at hprep
              by_cases hlpos : len > 0#usize
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hlpos), ok.injEq, Prod.mk.injEq] at hprep
                cases hprep.1
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hlpos)] at hprep
                obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
                rw [hd_ok, Std.bind_ok] at hprep
                exact ⟨{ s3 with due := d }, stateInv_with_due inv3 hd_bound, h3_arp, hprep⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)] at hprep
              exact ⟨s3, inv3, h3_arp, hprep⟩
          · exfalso
            rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), array_as_ref_eq, Std.bind_ok] at hprep
            have hlt_r : ready.val < s3.owed_len.val := by
              obtain ⟨r', hr', hr'_le, -, -⟩ := LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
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
            obtain ⟨n, hn, -, -, -, -⟩ := LinkLayerNdWire.owed_len_of_spec item
            rw [hn, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
            cases hprep.1
        by_cases hlt_a : s'.now < s3d.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_a), ok.injEq, Prod.mk.injEq] at hreq_or_lt
          obtain ⟨-, rfl⟩ := hreq_or_lt
          exact hwake_of_arp s3d inv3d.owed_start_lt inv3d.owed_len_le (by rw [h3d_arp.2.2.2.2.2]; exact harp_lt)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_a)] at hreq_or_lt
          have hge_a : s'.arp_due.val ≤ s'.now.val := by
            have : ¬ (s'.now.val < s3d.arp_due.val) := fun h => hlt_a h
            rw [h3d_arp.2.2.2.2.2] at this; omega
          have hcond3 :
              (s3d.addresses_len.val = 0 ∧ ∃ u : U64, s3d.unheld_since = .At u ∧ s3d.now.val < u.val + s3d.keep_ms.val) ∨
              (s3d.addresses_len.val > 0 ∧
                ((∃ n ∈ s3d.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
                  (s3d.now.val ≥ U64.max - 1 ∧
                    fictionet_layer_link.Link.free_place Mem s3d s3d.now = ok 8#usize))) := by
            rcases hpost with ⟨h0, u, hu, hlv⟩ | ⟨hpos, hunres | ⟨hfp8, hlt_m1⟩⟩
            · left; exact ⟨by rw [h3d_arp.2.1]; exact h0, u, by rw [h3d_arp.2.2.2.1]; exact hu,
                by rw [h3d_arp.1, h3d_arp.2.2.2.2.1]; exact hlv⟩
            · right; refine ⟨by rw [h3d_arp.2.1]; exact hpos, Or.inl ?_⟩
              rw [h3d_arp.2.2.1]; exact hunres
            · right; refine ⟨by rw [h3d_arp.2.1]; exact hpos, Or.inr ⟨?_, ?_⟩⟩
              · rw [h3d_arp.1]; by_contra hlt_n; exact absurd (hlt_m1 (by omega)) (by omega)
              · rw [free_place_congr s3d s' h3d_arp.2.2.1 h3d_arp.1]; exact hfp8
          have hs''_arp := request_header_busy_of_resolve4 inv3d
            (by rw [h3d_arp.2.2.2.2.2]; exact harp_lt) hreq_or_lt hcond3
          obtain ⟨_, s3', hreq', hs3'_f, inv3', -, -⟩ := request_header_spec inv3d
          rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at hreq'; obtain ⟨-, rfl⟩ := hreq'
          exact hwake_of_arp s'' inv3'.owed_start_lt inv3'.owed_len_le hs''_arp
      · exfalso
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
      have heth := LinkStationSend.header_eth Mem s rq a inv.medium hhop
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = _ at ho
      rw [heth] at ho
      obtain ⟨esF, qF, hrunsF, hsilF, hclkF, hndF, invF, hfreshF, hstep⟩ : ∃ esF qF,
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) esF qF ∧
          (∀ e ∈ esF,
            (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
            (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
            (_root_.Link.Calls.rfc c).time e = none) ∧
          qF.arp.clock = q.arp.clock ∧ qF.nd = q.nd ∧ StateInv c s qF ∧
          (∀ ea ∈ qF.arp.table, qF.arp.clock < ea.2 + c.station.timeout) ∧
          _root_.Link.Calls.Step c qF
            (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) qF := by
        by_cases hbig : rq.bytes > MTU
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbig), ok.injEq] at ho
          cases ho
          have hgt : rq.bytes.val > 1500 := by
            have hmtu : MTU.val = 1500 := by simp [MTU]
            scalar_tac
          exact ⟨[], q, .nil rfl, by simp, rfl, rfl, inv, hfresh,
            ⟨Or.inl ⟨rfl, Or.inl ⟨by simp [a.property], hgt⟩⟩, rfl⟩⟩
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
              obtain ⟨esU, q1, hrunsU, hsilU, hclkU, haddrU, hndU, inv1, hfresh1, hnone⟩ :=
                inv.forget_unkept (core.num.U32.from_be_bytes a) hnot_live
                  (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh
              have haddrs_nil : q1.addrs4 = [] := by rw [haddrU]; simp [inv.addrs4_eq, h0]
              have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
                  ea.1.spa = a.val.map _root_.Link.ofWire := by
                rintro ⟨ea, hea, -, hspa⟩
                exact hnone ea hea (by rw [hspa, hbytes_a])
              exact ⟨esU, q1, hrunsU, hsilU, hclkU, hndU, inv1, hfresh1,
                ⟨Or.inr (Or.inl ⟨rfl, by simp [a.property], hne_bc, hne_mc, hno_tbl, haddrs_nil⟩), rfl⟩⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (esF ++ [ev]) qF :=
        runs_append hrunsF (runs_single hstep)
      have hbF : esF.flatMap (_root_.Link.Calls.rfc c).below = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).1)
      have haF : esF.flatMap (_root_.Link.Calls.rfc c).above = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).2.1)
      have huF : esF.flatMap (_root_.Link.Calls.rfc c).up = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).2.2.1)
      have hdF : esF.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).2.2.2.1)
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by rw [List.flatMap_append, hbF]; simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, haF]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by rw [List.flatMap_append, huF]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by rw [List.flatMap_append, hdF]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (esF ++ [ev])
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact onTime_of_cleanAt hrun hrun_es inv invF (le_max_left _ _)
          (by rw [hclkF, inv.clock_eq]; exact le_max_left _ _)
          (fun hcl => cleanAt_of_nd_eq hcl (le_of_eq hclkF.symm)
            (by rw [hndF]; exact nd_with_missed_false hcl.1) (by rw [hndF]; exact hcl.1) rfl rfl)
      refine ⟨esF ++ [ev], ⟨qF, runs_append hrun hrun_es, hkept', invF, hsol, hfreshF⟩,
        at_of_time_eq (fun e he => ?_), hon⟩
      rcases List.mem_append.mp he with h | h
      · exact Or.inl (hsilF e h).2.2.2.2
      · simp only [List.mem_singleton] at h; subst h
        left; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | V6 a =>
    obtain ⟨o, ho, hnow, hlater, hnever⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hle_mtu, -, -, -, -⟩ := hnow _ rfl
      have hmtu_le : s.nd.link_mtu.val ≤ 1500 := inv.mtu_bounds.2
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, hnow_devref _⟩
      intro now out hout_ge hout_eq
      obtain ⟨s1, out', es, q1, hwr, hlen', hdrop, hrun_es, hb_es, ha_es, hu_es, hd_es, ht_es, hclk1, inv1, hcl1⟩ :=
        wrap_v6_full inv rq a hhop _ ho now out hout_ge hout_eq
      have hsol1 : SolicitAtInv s1 := by
        have hw_rs : rsFields s1.nd = rsFields s.nd := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') at hwr
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved at hwr
          rw [inv.medium] at hwr
          have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
            have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, hhop] at hwr
          obtain ⟨od, -, hwr⟩ := bind_ok_elim hwr
          cases od with
          | none => rw [ok.injEq, Prod.mk.injEq] at hwr; rw [← hwr.1]
          | some _ =>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth] at hwr
            obtain ⟨s2, _, hbr, hwr⟩ := bind_pair_ok_elim hwr
            obtain ⟨_, -, hbr⟩ := bind_ok_elim hbr
            obtain ⟨s2', hw6, hbr⟩ := bind_ok_elim hbr
            rw [ok.injEq, Prod.mk.injEq] at hbr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            rw [ok.injEq, Prod.mk.injEq] at hwr
            rw [← hwr.1, ← hbr.1]
            simpa [rsFields] using wrapping6_rs_eq hw6
        exact solicitAtInv_of_rsFields hw_rs hsol
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ 1514 := by
        rw [Machines.Calls.pad_length, h60]
        change max 60 out'.length ≤ 1514
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      obtain ⟨es_all, -, -, hrel', hat, hon, -, -, -, -⟩ :=
        finish_topRel hrun hkept inv hrun_es (now := now)
          (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                  .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
          (by simpa [Machines.Calls.tookBelow] using hb_es)
          (by simpa [Machines.Calls.tookAbove, linkReading, readAddress, hhop, h14] using ha_es)
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu_es])
          (by rw [hd_es]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading, h60])
          ht_es inv1 hsol1 hclk1 hcl1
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
      obtain ⟨s2, -, q2, hres6', -, -, -, -, -, -, inv2, -, hs2_now, hbusy6⟩ :=
        deps.resolve6_spec inv1 (core.num.U128.from_be_bytes a)
      rw [hres6, ok.injEq] at hres6'; subst hres6'
      have haddr_ne1 : core.num.U128.from_be_bytes a ≠ 1#u128 := by
        intro h1
        have ho_u := ho
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok .Later at ho_u
        unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at ho_u
        simp only [hhop, Std.bind_ok, uncurry_apply_pair] at ho_u
        rw [inv.medium] at ho_u
        simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, lift,
          h1, decide_true, Bool.or_true] at ho_u
        split_ifs at ho_u <;> simp at ho_u
      have hcond6_1 :
          (Link.stale_would_fill_active Mem s1 (.V6 a) = ok true ∧ activeCount s1.nd.cache.val = 7 ∧
            core.num.U128.from_be_bytes a ≠ 1#u128) ∨
          (Link.destination Mem s1 (.V6 a) = ok none ∧
            let addr := core.num.U128.from_be_bytes a
            addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
            (∃ src, nd.Nd.assigned_source Mem s1.nd = ok src ∧
              (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s1.nd = ok true))) :=
        hcond6.imp (fun h => ⟨h.1, h.2, haddr_ne1⟩) id
      have hguard6 :
          (∃ s₀, linkLayer.prepare s₀ s1.now = ok (none, s1)) ∨
          (Link.stale_would_fill_active Mem s' (.V6 a) = ok true ∧ activeCount s'.nd.cache.val = 7) ∨
          Link.destination Mem s' (.V6 a) = ok none := by
        rcases hguard with ⟨s₀, hprep₀⟩ | hlat'
        · left
          have hnow_le : now.val ≤ s.now.val := prepare_now_ge hprep₀
          have hnow1_eq : now1 = s.now := UScalar.eq_of_val_eq (by rw [hnow1_val]; omega)
          have hs1_eq : s1 = s := by dsimp only [s1]; rw [hnow1_eq]
          rw [hs1_eq]
          exact ⟨s₀, prepare_at_output_now hprep₀⟩
        · obtain ⟨o', ho', -, hlater', -⟩ := LinkLayerNdWire.header_v6_spec inv2 rq a hhop
          change linkLayer.header s' rq = ok o' at ho'
          rw [hlat', ok.injEq] at ho'; subst ho'
          obtain ⟨-, hcond'⟩ := hlater' rfl
          rcases hcond' with hsf | hdst
          · exact Or.inr (Or.inl hsf)
          · exact Or.inr (Or.inr hdst.1)
      obtain ⟨hbusy_s', hprep_s'⟩ := hbusy6 a rfl hcond6_1 hguard6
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
        exact onTime_of_cleanAt hrun hrun_es inv inv (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, hfresh⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon⟩

private theorem emit_eq_at_now (s : ArrayLink) (now : U64) (hle : now.val ≤ s.now.val)
    (out : Slice U8) :
    linkLayer.emit s s.now out = linkLayer.emit s now out := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s s.now out =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  rw [advance_spec, advance_spec]
  have h1 : ¬ (now > s.now) := fun h => by have : s.now.val < now.val := h; omega
  have h2 : ¬ (s.now > s.now) := fun h => by have : s.now.val < s.now.val := h; omega
  simp only [h1, h2, ↓reduceIte]

/-- `emit` of the ready Neighbor Discovery frame at `s3` (`prepare`'s branch
A1), as one event of the reading; when no Duplicate Address Detection
solicitation is ready, that event is not one. -/
theorem a1_emit_core {c : _root_.Link.Calls.Config} {s3 : ArrayLink} {q_r : _root_.Link.Calls.State}
    {now : U64} {ready len : Usize} (inv_r : StateInv c s3 q_r) (hsol_r : SolicitAtInv s3)
    (hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3)
    (hready : discovery.Link.ready_owed_offset Mem s3 = ok ready) (hreq_eq : ready = s3.owed_len)
    (hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hmax_s3 : max s3.now.val now.val = s3.now.val)
    (out : Slice U8) (hout_len : out.length = len.val) :
    ∃ s'' out' es_w q'',
      linkLayer.emit s3 now out = ok (s'', out') ∧
      out'.length = len.val ∧
      Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) es_w q'' ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es_w.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (∀ e ∈ es_w, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s3.now.val now.val)) ∧
      StateInv c s'' q'' ∧ SolicitAtInv s'' ∧
      q''.arp.clock = max s3.now.val now.val ∧
      (CleanAt c s3 q_r (max s3.now.val now.val) → CleanAt c s'' q'' (max s3.now.val now.val)) ∧
      ((¬ ∃ dad, discovery.Link.ready_dad Mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val) →
        FramesNotDad c es_w) := by
  have hpos_v : 0 < len.val := hlen_pos
  obtain ⟨s'', out', ev, q'', hwnr, hout'_len, hstep_nd, hbe, hae, hue, hde, hte, inv''⟩ :=
    LinkLayerNdWire.write_nd_ready_spec inv_r out len hlen_s3 hpos_v hout_len
  have hsol'' : SolicitAtInv s'' := write_nd_ready_preserves_solicitAtInv hwnr hsol_r
  have hcl'' : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
    emit_frame_step_preserves_cleanAt hstep_nd hbe hae hue hde hte inv''
  have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
      hwnr, Std.bind_ok]
    simp
  refine ⟨s'', out', [ev], q'', hemit, hout'_len, runs_single hstep_nd,
    by simp [hbe], by simp [hae], by simp [hue], by simp [hde],
    by intro e he; simp at he; subst he; exact Or.inr (by rw [hte, hmax_s3]),
    inv'', hsol'',
    by have := step_clock hstep_nd; rw [hte] at this; rw [this.2, hmax_s3],
    by rw [hmax_s3]; exact hcl'', ?_⟩
  intro hndr e he _ t a opts ip icmp r w heq
  simp only [List.mem_singleton] at he
  subst he; subst heq
  have ht : t = s3.now.val := by
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hte; exact hte
  subst ht
  exact hndr (dad_ready_of_step inv_r hstep_nd)

/-- `prepare`'s branch A1 when a Duplicate Address Detection solicitation is
ready: `emit` sends it, and `unsent` refuses it without counting it. -/
theorem a1_dad_parts {c : _root_.Link.Calls.Config} {s3 : ArrayLink}
    {l es_all : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {ready len dad : Usize}
    (hrel_h : TopRel c s3 (l ++ es_all) h)
    (hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3)
    (hready : discovery.Link.ready_owed_offset Mem s3 = ok ready) (hreq_eq : ready = s3.owed_len)
    (hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hnow_le : now.val ≤ s3.now.val)
    (hdad : discovery.Link.ready_dad Mem s3 s3.now = ok dad) (hdlt : dad.val < s3.nd.own_len.val) :
    (∀ out : Slice U8, out.length = len.val →
      ∃ s'' out' es', linkLayer.emit s3 now out = ok (s'', out') ∧ out'.length = len.val ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit () out'.val)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s3 now f = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request ()), Machines.Calls.Ev.unsent f]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
  have hmax_s3 : max s3.now.val now.val = s3.now.val := Nat.max_eq_left hnow_le
  obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, -⟩ := hrel_h
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es_w, q'', hemit, hout'_len, hrun_w, hbw, haw, huw, hdw, htw,
      inv'', hsol'', hclk'', hcl'', -⟩ :=
      a1_emit_core inv_r hsol_r hadv3 hready hreq_eq hlen_s3 hlen_pos hmax_s3 out hout_len
    obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_w (now := now)
        (xs := [.down (.unit () out'.val)])
        (by simpa [Machines.Calls.tookBelow] using hbw)
        (by simpa [Machines.Calls.tookAbove] using haw)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huw])
        (by rw [hdw]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        htw inv'' hsol'' hclk'' hcl''
    exact ⟨s'', out', es_em, hemit, hout'_len, hrel'', hat', hon'⟩
  · intro f
    have hready' : discovery.Link.ready_owed_offset Mem s3 = ok s3.owed_len := by
      rw [hready, hreq_eq]
    obtain ⟨s_u, es_u, q_u, hun, hrun_u, hbu, hau, huu, hdu, htu, inv_u, hsol_u, hclk_u, hcl_u⟩ :=
      dad_unsent_spec inv_r hsol_r now hnow_le hready' dad hdad hdlt f
    obtain ⟨es_all', -, -, hrel'', hat', hon', -, -, -, -⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_u (now := now)
        (xs := [.down (.request ()), .unsent f])
        (by rw [hbu]; simp [Machines.Calls.tookBelow, linkReading])
        (by simpa [Machines.Calls.tookAbove] using hau)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huu])
        (by rw [hdu]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        (fun e he => Or.inr (by rw [htu e he, hmax_s3])) inv_u hsol_u
        (by rw [hclk_u, hmax_s3]) (by rw [hmax_s3]; exact hcl_u)
    exact ⟨s_u, es_all', hun, hrel'', hat', hon'⟩

private theorem arp_output_at {c : _root_.Link.Calls.Config}
    {emission : ArrayLink} {state : _root_.Link.Calls.State} (valid : StateInv c emission state)
    (now : U64) (heldClock : now.val ≤ emission.now.val)
    (ready : discovery.Link.ready_owed_offset Mem emission = ok emission.owed_len)
    (noNd : discovery.Link.nd_ready_len Mem emission emission.now = ok 0#usize)
    (recheck : Link.request_header Mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission)) :
    (∀ out, linkLayer.emit emission now out = Link.write_request Mem emission out) ∧
    (∀ (refusal : fictionet_interface_datagrams.SendRefusal) (scratch : Slice U8) back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := MIN_FRAME } = ok (scratch, back) →
      linkLayer.unsent emission now refusal =
        (do let (next, _) ← linkLayer.emit emission now scratch; ok next)) := by
  have noAdvance : Link.advance Mem emission now = ok emission := by
    rw [advance_spec, ite_eq_right (by intro h; exact (Nat.not_lt_of_ge heldClock) h)]
  obtain ⟨length, dad, ns, _, rs, dadRead, nsRead, _, rsRead, lengthRead, -, -, -, -, -, readyIff⟩ :=
    LinkLayerNdWire.nd_ready_len_spec emission emission.now valid.own_len_le
  rw [noNd, ok.injEq] at lengthRead
  subst length
  obtain ⟨noDad, noNs, noRs⟩ := readyIff.mp rfl
  have dadNone : ¬ dad < emission.nd.own_len := by
    intro h
    have below : dad.val < emission.nd.own_len.val := h
    omega
  have ndNoOutput (out : Slice U8) :
      discovery.Link.write_nd_ready Mem emission emission.now out = ok (false, emission, out) := by
    unfold discovery.Link.write_nd_ready
    rw [dadRead, Std.bind_ok, ite_eq_right dadNone, nsRead, Std.bind_ok]
    have cacheCount : nd.Nd.cache_len Mem emission.nd = ok 8#usize := by
      unfold nd.Nd.cache_len
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
      congr 1
      exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, emission.nd.cache.property])
    have nsNone : ¬ ns < 8#usize := by
      intro h
      have below : ns.val < 8 := h
      omega
    rw [cacheCount, Std.bind_ok, ite_eq_right nsNone, rsRead, Std.bind_ok, noRs]
    rfl
  constructor
  · intro out
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission now out = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [noAdvance, Std.bind_ok, ready, Std.bind_ok, ite_eq_left rfl, ndNoOutput, Std.bind_ok]
    rfl
  · intro refusal scratch back scratchRead
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem emission now refusal = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
    rw [noAdvance, Std.bind_ok, ready, Std.bind_ok, ite_eq_left rfl, dadRead, Std.bind_ok, ite_eq_right dadNone]
    unfold Link.drop_unsent
    rw [ite_eq_left rfl, noNd, Std.bind_ok, ite_eq_right (by decide : ¬ 0#usize > 0#usize),
      recheck, Std.bind_ok]
    have fits : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
      have frameSize : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
      change MIN_FRAME.val ≤ _
      rw [size, frameSize]
      decide
    simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
      ↓reduceIte, lift, Std.bind_ok, ite_eq_left fits]
    rw [scratchRead, Std.bind_ok]
    simp only [uncurry_apply_pair]
    have clock := emit_eq_at_now emission now heldClock scratch
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission emission.now scratch =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission now scratch at clock
    rw [clock]

/-- `MeetsRfc.prepare` for `ArrayLink` (including `emit`, `unsent`, `deferred`, unconditional `OnTime (t+1) t`,
`¬ Due`, and quiescence `Finished`). -/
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
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          TopRel c s'' (l ++ es ++ es') h ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, hrun, hkept, inv, hsol, hfresh⟩ := hrel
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
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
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
  obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hsol2, hclean2, hs2_now⟩ :
      ∃ s2 es2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 ∧
        es2.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s2 q2 ∧ SolicitAtInv s2 ∧
        (CleanAt c s1 q1 now1.val → CleanAt c s2 q2 now1.val) ∧
        s2.now = now1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2, hs2n, -⟩ :=
        deps.timers_spec inv1 hge
      exact ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2,
        (timers_now_solicit htm).2 hsol1, hcl2, hs2n⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl⟩
  -- Step 3: optional `prune_owed`
  obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hsol3, hclean3, hs3_now, hpruned3, hnd_max_due3⟩ :
      ∃ s3 es3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        Machines.Rfc.Runs (fun x => x = q2) (_root_.Link.Calls.Step c) es3 q3 ∧
        es3.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es3, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s3 q3 ∧ SolicitAtInv s3 ∧
        (CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val) ∧
        s3.now = now1 ∧
        (∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          (∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val ≤ t0.val + 1000) ∧
          (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∃ en, q3.nd.cache (ip6Of out.destination) = some en ∧
              en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
          (s3.due = core.num.U64.MAX → out.target_link = .Resolve →
            ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.next_due Mem s3 = ok core.num.U64.MAX →
          s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX) := by
    by_cases hpos_o : s2.owed_len > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos_o)]
      have hs2_n : s1.now = s2.now := hs2_now.symm
      rw [hs2_n]
      obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hcl3,
        hs3n, -, -, -, -, -, -, -, hpr_post⟩ := deps.prune_owed_spec inv2
      exact ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, by simpa [hs2_now] using ht3,
        inv3, (prune_owed_now_solicit hpr).2 hsol2, by simpa [hs2_now] using hcl3, hs3n.trans hs2_now,
        hpr_post, fun hge_d hnd_max => Or.inr (prune_owed_due_max_of_next_due_max inv2 hpr hge_d hnd_max)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos_o)]
      have hlen0 : s2.owed_len.val = 0 := by
        have : ¬ (0 < s2.owed_len.val) := fun h => hpos_o (by scalar_tac)
        omega
      refine ⟨s2, [], q2, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv2, hsol2, id, hs2_now, ?_, fun _ _ => Or.inl hlen0⟩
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
  -- Shared `deferred` helper (no-op default)
  have hdef_of : ∀ {s' : ArrayLink} {es_all : List _root_.Link.Calls.Ev},
      TopRel c s' (l ++ es_all) h →
      ∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es') h ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
    intro s' es_all hrel'
    exact ⟨s', [], rfl, by simpa using hrel', by simp [Machines.Rfc.At], fun hrec => by simpa using hrec⟩
  -- Shared `emit` + `unsent` builder from an emit run
  have hbuild_emit_unsent : ∀ {s' : ArrayLink} {es_all : List _root_.Link.Calls.Ev}
      (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (hrel' : TopRel c s' (l ++ es_all) h)
      (hle96 : hd.len.val ≤ 96)
      (hunsent_via_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal) (s_scr : Slice U8) (back : _),
        core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          (Array.repeat 96#usize 0#u8) { «end» := hd.len } = ok (s_scr, back) →
        ∀ s'' out', linkLayer.emit s' now s_scr = ok (s'', out') → linkLayer.unsent s' now f = ok s'')
      (hcore : ∀ (q_r : _root_.Link.Calls.State)
        (hrun_r : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) (l ++ es_all) q_r)
        (inv_r : StateInv c s' q_r) (hsol_r : SolicitAtInv s')
        (hfresh_r : ∀ ea ∈ q_r.arp.table, q_r.arp.clock < ea.2 + c.station.timeout)
        (out : Slice U8), out.length = hd.len.val →
        ∃ s'' out' es_w q'',
          linkLayer.emit s' now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) es_w q'' ∧
          es_w.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
          es_w.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es_w.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es_w.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
          (∀ e ∈ es_w, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some (max s'.now.val now.val)) ∧
          StateInv c s'' q'' ∧ SolicitAtInv s'' ∧
          q''.arp.clock = max s'.now.val now.val ∧
          (CleanAt c s' q_r (max s'.now.val now.val) → CleanAt c s'' q'' (max s'.now.val now.val)) ∧
          FramesNotDad c es_w),
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit hd.requested out'.val)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
      (∀ f : fictionet_interface_datagrams.SendRefusal,
        ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
          TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.request hd.requested), Machines.Calls.Ev.unsent f]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
    intro s' es_all hd hrel' hle96 hunsent_via_emit hcore
    obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, hfresh_r⟩ := hrel'
    constructor
    · intro out hout_len
      obtain ⟨s'', out', es_w, q'', hemit, hout'_len, hrun_w, hbw, haw, huw, hdw, htw,
        inv'', hsol'', hclk'', hcl'', -⟩ := hcore q_r hrun_r inv_r hsol_r hfresh_r out hout_len
      obtain ⟨es_em, -, -, hrel'', hat', hon', -, -, -, -⟩ :=
        finish_topRel hrun_r hkept_r inv_r hrun_w (now := now)
          (xs := [.down (.unit hd.requested out'.val)])
          (by simpa [Machines.Calls.tookBelow] using hbw)
          (by simpa [Machines.Calls.tookAbove] using haw)
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huw])
          (by rw [hdw]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
          htw inv'' hsol'' hclk'' hcl''
      exact ⟨s'', out', es_em, hemit, hout'_len, hrel'', hat', hon'⟩
    · intro f
      obtain ⟨s_scr, back, hscr, hscr_len⟩ := scratch_slice_ok hd.len hle96
      obtain ⟨s'', out', es_w, q'', hemit, -, hrun_w, hbw, haw, huw, hdw, htw,
        inv'', hsol'', hclk'', hcl'', hnd_w⟩ := hcore q_r hrun_r inv_r hsol_r hfresh_r s_scr hscr_len
      have hun : linkLayer.unsent s' now f = ok s'' := hunsent_via_emit f s_scr back hscr s'' out' hemit
      obtain ⟨es_u, hrun_u, hbu, hau, huu, hdu, htu⟩ :=
        unsent_run_of_emit_run hrun_w hbw haw huw hdw htw hnd_w f
      obtain ⟨es_all', -, -, hrel'', hat', hon', -, -, -, -⟩ :=
        finish_topRel hrun_r hkept_r inv_r hrun_u (now := now)
          (xs := [.down (.request hd.requested), .unsent f])
          (by rw [hbu]; simp [Machines.Calls.tookBelow, linkReading])
          (by simpa [Machines.Calls.tookAbove] using hau)
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huu])
          (by rw [hdu]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
          htu inv'' hsol'' hclk'' hcl''
      exact ⟨s'', es_all', hun, hrel'', hat', hon'⟩
  -- Shared `none` finishing helper
  have hfinish_none : ∀ {s' : ArrayLink} {q' : _root_.Link.Calls.State}
      (inv' : StateInv c s' q') (hsol' : SolicitAtInv s')
      (hclk' : q'.arp.clock = max s.now.val now.val)
      (hs'_now : s'.now = now1)
      (hs'_owed : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len ∧
        s'.nd = s3.nd ∧ (s'.due = core.num.U64.MAX → s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX))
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
          (∀ f : fictionet_interface_datagrams.SendRefusal,
            ∃ s'' es', linkLayer.unsent s_out now f = ok s'' ∧
              TopRel c s'' (l ++ es_out ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)) ∧
          (∃ s'' es', linkLayer.deferred s_out now = ok s'' ∧
            TopRel c s'' (l ++ es_out ++ es') h ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now))) ∧
        (o = none →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
            ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
          ((∃ s'', linkTakes.pull s_out now = ok (.Nothing, s'')) →
            (∀ w : U64, linkLayer.wake s_out = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
              ¬ (_root_.Link.Calls.rfc c).Due (l ++ es_out) ((_root_.Link.Calls.rfc c).clock l now)) ∧
            ∀ w : U64, linkLayer.wake s_out = ok w → w.val = U64.max →
              (_root_.Link.Calls.rfc c).Recoverable (l ++ es_out) ((_root_.Link.Calls.rfc c).latest (l ++ es_out)) →
              (_root_.Link.Calls.rfc c).Finished (l ++ es_out))) := by
    intro s' q' inv' hsol' hclk' hs'_now hs'_owed hclean' hprep_eq hrun_p
    obtain ⟨es_all, qf, hrun_all, hrel', hat, hon, invf, -, hfreshf, hclean_all⟩ :=
      finish_topRel hrun hkept inv hrun_p (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13)
        (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, hu13])
        (by simp [Machines.Calls.downs, hd13])
        ht13 inv' hsol' hclk' hclean'
    refine ⟨none, s', es_all, hprep_eq, by simpa using hrel', hat, (fun _ hc => by cases hc),
      fun _ => ⟨?_, fun _ => ⟨fun _ _ _ hd => hd, ?_⟩⟩⟩
    · rw [hclk]
      apply onTime_of_cleanAt hrun hrun_all inv invf (le_max_left _ _)
        (by rw [invf.clock_eq, hs'_now, hnow1_val]; omega)
      intro hcl
      have hcl_now := hclean_all hcl
      rw [← hnow1_val, ← hs'_now] at hcl_now ⊢
      exact deps.prepare_none_not_overdue now inv invf hprep_eq hcl_now
    · intro w hw hw_max hrec
      have hs'_due_max : s'.due = core.num.U64.MAX := by
        obtain ⟨off, w', -, hw', -, hw'_eq, -⟩ :=
          LinkLayerProgress.wake_eval s' invf.owed_start_lt invf.owed_len_le
        rw [hw, ok.injEq] at hw'; subst hw'
        have hnat := u64_max_nat; have hmax := u64_max_val
        rw [hw'_eq] at hw_max
        split at hw_max
        · change (0 : Nat) = U64.max at hw_max; omega
        · split at hw_max
          · rename_i hlt_a
            have hlt_v : s'.arp_due.val < s'.due.val := hlt_a
            have hbd : s'.due.val ≤ U64.max := by have := s'.due.hBounds; simp [UScalarTy.numBits] at *; omega
            omega
          · exact UScalar.eq_of_val_eq (by rw [hw_max, hmax])
      apply LinkLayerProgress.quiescent_finished_of_pruned invf (runs_append hrun hrun_all) hw hw_max _ hfreshf hrec
      intro out hm hres
      rw [hs'_owed.1, hs'_owed.2.1, hs'_owed.2.2.1] at hm
      rw [hs'_owed.2.2.2.1]
      rcases hs'_owed.2.2.2.2 hs'_due_max with how0 | hs3_max
      · rw [how0, ringElems_zero] at hm; cases hm
      · exact (hpruned3 out hm).2.2 hs3_max hres
  -- Step 4: `ready_owed_offset`
  obtain ⟨ready, hready, hready_le, hready_prev, hready_at⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hprep_prefix : linkLayer.prepare s now =
      (if ready = s3.owed_len then
        if s1.now >= s3.due then do
          let len ← discovery.Link.nd_ready_len Mem s3 s1.now
          if len > 0#usize then ok (some { len, requested := (), least := 0#usize }, s3)
          else do
            let d ← discovery.Link.next_due Mem s3
            if s1.now < s3.arp_due then ok (none, { s3 with due := d })
            else fictionet_layer_link.Link.request_header Mem { s3 with due := d }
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
      obtain ⟨len, -, -, -, -, -, -, -, -, hlen_ok, hlen_le86, -, -, -, -, -⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hlen_ok, Std.bind_ok] at hprep_prefix
      by_cases hlen_pos : len > 0#usize
      · -- Branch A1: ND ready frame (`dadNs` / `ns` / `rs`)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)] at hprep_prefix
        let hd_nd : fictionet_core.layer.Header fictionet_interface_frames.Device :=
          { len, requested := (), least := 0#usize }
        obtain ⟨es_all, qf, -, hrel', hat, hon, invf, -, hfreshf, -⟩ :=
          finish_topRel hrun hkept inv hrun13 (xs := [])
            (by simpa [Machines.Calls.tookBelow] using hb13)
            (by simpa [Machines.Calls.tookAbove] using ha13)
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
            (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
            ht13 inv3 hsol3 hclk3 hclean13
        have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
        refine ⟨some hd_nd, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
        intro hd' hhd; cases hhd
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by
          rw [hs3_now]; exact hlen_ok
        have hnow_le3 : now.val ≤ s3.now.val := by rw [hs3_now]; exact hnow_le_now1
        by_cases hdr : ∃ dad, discovery.Link.ready_dad Mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val
        · obtain ⟨dad, hdad, hdlt⟩ := hdr
          obtain ⟨hemit_part, hunsent_part⟩ :=
            a1_dad_parts hrel_h hadv3 hready hreq_eq hlen_s3 hlen_pos hnow_le3 hdad hdlt
          exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, hon, hemit_part, hunsent_part,
            hdef_of hrel_h⟩
        obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent hd_nd hrel_h (by dsimp only [hd_nd]; omega)
          (fun f s_scr back hscr s'' out' hemit => by
            obtain ⟨dad, hdad, -, -, -⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
            have hnlt : ¬ (dad < s3.nd.own_len) := by
              intro h; exact hdr ⟨dad, hdad, h⟩
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
            rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
              hdad, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
            unfold fictionet_layer_link.Link.drop_unsent
            rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
              hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)]
            have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
              have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
              scalar_tac
            simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
            rw [hscr, Std.bind_ok]
            simp only [uncurry_apply_pair]
            have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
              rw [emit_eq_at_now s3 now hnow_le3]; exact hemit
            change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
            rw [hemit_now, Std.bind_ok]; rfl)
          (fun q_r _ inv_r hsol_r _ out hout_len => by
            obtain ⟨s'', out', es_w, q'', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
              a1_emit_core inv_r hsol_r hadv3 hready hreq_eq hlen_s3 hlen_pos
                (Nat.max_eq_left hnow_le3) out hout_len
            exact ⟨s'', out', es_w, q'', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13 hdr⟩)
        exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩
      · -- Branch A2: `len = 0`, refresh `due := next_due`, then check `arp_due` / `request_header`
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlen_pos)] at hprep_prefix
        obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd_ok, Std.bind_ok] at hprep_prefix
        let s3d : ArrayLink := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := stateInv_with_due inv3 hd_bound
        have hsol3d : SolicitAtInv s3d := hsol3
        have hdue_max_s3d : s3d.due = core.num.U64.MAX → s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX := by
          intro hdm
          have hge_s3 : s3.due.val ≤ s3.now.val := by rw [hs3_now]; exact hge_due
          exact hnd_max_due3 hge_s3 (by change d = core.num.U64.MAX at hdm; rw [← hdm]; exact hd_ok)
        by_cases hlt_arp : s1.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
          exact hfinish_none inv3d hsol3d hclk3 hs3_now ⟨rfl, rfl, rfl, rfl, hdue_max_s3d⟩ hclean13 hprep_prefix hrun13
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
          obtain ⟨o_r, s4, hreq, hs4_f, inv4, hsome_r, -⟩ := request_header_spec inv3d
          rw [hreq] at hprep_prefix
          cases o_r with
          | none =>
            have hsol4 : SolicitAtInv s4 := by rw [hs4_f]; exact hsol3d
            exact hfinish_none inv4 hsol4 hclk3 (by rw [hs4_f]; exact hs3_now)
              (by rw [hs4_f]; exact ⟨rfl, rfl, rfl, rfl, hdue_max_s3d⟩)
              (fun hcl => by rw [hs4_f]; exact hclean13 hcl) hprep_prefix hrun13
          | some hd_r =>
            obtain ⟨rfl, hs4_eq, idx, hwanted, hidx_lt⟩ := hsome_r _ rfl
            rw [hs4_eq] at hprep_prefix
            have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
            obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
              finish_topRel hrun hkept inv hrun13 (xs := [])
                (by simpa [Machines.Calls.tookBelow] using hb13)
                (by simpa [Machines.Calls.tookAbove] using ha13)
                (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
                (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
                ht13 inv3d hsol3d hclk3 hclean13
            have hrel_h : TopRel c s3d (l ++ es_all) h := by simpa using hrel'
            refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s3d, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
            intro hd' hhd; cases hhd
            obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent ⟨MIN_FRAME, (), 0#usize⟩ hrel_h (by dsimp only; rw [h60]; omega)
              (fun f s_scr back hscr s'' out' hemit => by
                have hlen0 : len.val = 0 := by have hnot : ¬ (0 < len.val) := fun h => hlen_pos h; omega
                have hrl_d0 : discovery.Link.nd_ready_len Mem s3d s3d.now = ok 0#usize := by
                  have h0 : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
                    rw [hs3_now, hlen_ok]; congr 1; exact UScalar.eq_of_val_eq hlen0
                  exact nd_ready_len_zero_with_due s3 d s3.now inv3.own_len_le h0
                have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
                have hadv3d : fictionet_layer_link.Link.advance Mem s3d now = ok s3d := by
                  rw [advance_spec]
                  have hnot : ¬ (now > s3d.now) := by
                    intro h; have hlt : s3.now.val < now.val := h; rw [hs3_now] at hlt; omega
                  simp only [hnot, ↓reduceIte]
                obtain ⟨ready_d, hready_d, hready_d_le, -, hready_d_at⟩ :=
                  LinkLayerProgress.ready_owed_offset_spec s3d inv3d.owed_start_lt inv3d.owed_len_le
                have hready_d_eq : ready_d = s3d.owed_len := by
                  by_contra hne
                  have hlt_d : ready_d.val < s3.owed_len.val := by
                    have : ready_d.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
                    change ready_d.val ≤ s3.owed_len.val at hready_d_le; omega
                  obtain ⟨out_p, hget_p, hres_p⟩ := hready_prev ready_d.val (by rw [hreq_eq]; exact hlt_d)
                  have hat := hready_d_at hlt_d
                  change (match (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready_d.val]? with
                    | some (Owed.Arp _) => True
                    | some (Owed.Nd out) => out.target_link = .Known
                    | none => False) at hat
                  rw [hget_p] at hat; dsimp only at hat; rw [hres_p] at hat; cases hat
                change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3d now f = _
                unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
                rw [hadv3d, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq)]
                obtain ⟨lenx, dadx, _, _, _, hdadx, _, _, _, hlenx, _, _, _, _, _, hiffx⟩ :=
                  LinkLayerNdWire.nd_ready_len_spec s3d s3d.now inv3d.own_len_le
                have hl0 : lenx.val = 0 := by rw [hrl_d0, ok.injEq] at hlenx; rw [← hlenx]; rfl
                have hdx : dadx.val = s3d.nd.own_len.val := (Iff.mp hiffx hl0).1
                have hnx : ¬ (dadx < s3d.nd.own_len) := by
                  intro h; have : dadx.val < s3d.nd.own_len.val := h; omega
                rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)]
                unfold fictionet_layer_link.Link.drop_unsent
                rw [ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
                  hrl_d0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq, hs4_eq, Std.bind_ok]
                have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
                  have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                    simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
                  scalar_tac
                simp only [uncurry_apply_pair, core.option.Option.is_some, ↓reduceIte, lift, Std.bind_ok,
                  ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
                rw [hscr, Std.bind_ok]
                simp only [uncurry_apply_pair]
                have hemit_now : linkLayer.emit s3d s3d.now s_scr = ok (s'', out') := by
                  rw [emit_eq_at_now s3d now (by change now.val ≤ s3.now.val; rw [hs3_now]; exact hnow_le_now1)]; exact hemit
                change (do let (self3, _) ← linkLayer.emit s3d s3d.now s_scr; ok self3) = ok s''
                rw [hemit_now, Std.bind_ok]; rfl)
              (fun q_r hrun_r inv_r hsol_r _ out hout_len => by
                obtain ⟨s'', out', es_w, q'', hwr, hout'_len, hrun_w, hbw, haw, huw, hdw, htw, inv'', hs''_nd, hcl_w, hnd_w⟩ :=
                  write_request_preserves_nd inv_r idx hwanted hidx_lt out (by rw [← h60]; exact hout_len)
                have hsol'' : SolicitAtInv s'' := solicitAtInv_of_rsFields (congrArg rsFields hs''_nd) hsol_r
                have hlen0 : len.val = 0 := by
                  have hnot : ¬ (0 < len.val) := fun h => hlen_pos h
                  omega
                obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl', -, -, -, -, -, hiff0⟩ :=
                  LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
                have hrl_eq : len' = len := by
                  rw [hs3_now] at hrl'; rw [hlen_ok, ok.injEq] at hrl'; exact hrl'.symm
                subst hrl_eq
                obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0.mp hlen0
                have hdad_d : discovery.Link.ready_dad Mem s3d s3d.now = ok dad := by
                  unfold discovery.Link.ready_dad at hdad ⊢; exact hdad
                have hrs_d : discovery.Link.ready_rs Mem s3d s3d.now = ok rs := by
                  unfold discovery.Link.ready_rs at hrs ⊢; exact hrs
                obtain ⟨ns3, src3, hsrc3, hns3, -, -, hns3_eq8⟩ :=
                  LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
                rw [hns, ok.injEq] at hns3; subst hns3
                obtain ⟨ns_d, src_d, hsrc_d, hns_d, -, hns_d_lt, -⟩ :=
                  LinkLayerNdWire.ready_ns_spec s3d s3d.now inv3d.own_len_le
                have hsrc_eq : src_d = src3 := by
                  change nd.Nd.assigned_source Mem s3.nd = ok src_d at hsrc_d
                  rw [hsrc3, ok.injEq] at hsrc_d; exact hsrc_d.symm
                have h2_d : ¬ (ns_d < 8#usize) := by
                  intro h
                  have hlt : ns_d.val < 8 := h
                  obtain ⟨hsnz, n, hn_get, hn_pred⟩ := hns_d_lt hlt
                  rcases hns3_eq8 hns_eq with hs0 | hnone
                  · exact hsnz (hsrc_eq.trans hs0)
                  · exact hnone ns_d.val hlt n hn_get hn_pred
                have hwnr_f : discovery.Link.write_nd_ready Mem s3d s3d.now out = ok (false, s3d, out) := by
                  unfold discovery.Link.write_nd_ready
                  rw [hdad_d, Std.bind_ok]
                  have h1 : ¬ (dad < s3d.nd.own_len) := by
                    intro h; have hlt : dad.val < s3.nd.own_len.val := h
                    omega
                  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns_d, Std.bind_ok]
                  have hclen : nd.Nd.cache_len Mem s3d.nd = ok 8#usize := by
                    unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
                    congr 1
                    exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.nd.cache.property])
                  rw [hclen, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2_d), hrs_d, Std.bind_ok, hrs_f]
                  simp
                have hadv3d : fictionet_layer_link.Link.advance Mem s3d now = ok s3d := by
                  rw [advance_spec]
                  have hnot : ¬ (now > s3d.now) := by
                    intro h; have hlt : s3.now.val < now.val := h; rw [hs3_now] at hlt; omega
                  simp only [hnot, ↓reduceIte]
                obtain ⟨ready_d, hready_d, hready_d_le, -, hready_d_at⟩ :=
                  LinkLayerProgress.ready_owed_offset_spec s3d inv3d.owed_start_lt inv3d.owed_len_le
                have hready_d_eq : ready_d = s3d.owed_len := by
                  by_contra hne
                  have hlt_d : ready_d.val < s3.owed_len.val := by
                    have : ready_d.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
                    change ready_d.val ≤ s3.owed_len.val at hready_d_le; omega
                  obtain ⟨out_p, hget_p, hres_p⟩ := hready_prev ready_d.val (by rw [hreq_eq]; exact hlt_d)
                  have hat := hready_d_at hlt_d
                  change (match (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready_d.val]? with
                    | some (Owed.Arp _) => True
                    | some (Owed.Nd out) => out.target_link = .Known
                    | none => False) at hat
                  rw [hget_p] at hat; dsimp only at hat; rw [hres_p] at hat; cases hat
                have hemit : linkLayer.emit s3d now out = ok (s'', out') := by
                  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3d now out = _
                  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
                  rw [hadv3d, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
                    hwnr_f, Std.bind_ok]
                  change (if false = true then ok (s3d, out) else Link.write_request Mem s3d out) = ok (s'', out')
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hwr
                have hmax_s3 : max s3d.now.val now.val = s3d.now.val :=
                  Nat.max_eq_left (by change now.val ≤ s3.now.val; rw [hs3_now]; exact hnow_le_now1)
                have hclk_q'' : q''.arp.clock = max s3d.now.val now.val := by
                  rw [hmax_s3, inv''.clock_eq]
                  have := runs_clock_eq_latest (runs_append hrun_r hrun_w)
                  have hlat := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c)
                    (at_of_time_eq htw)
                  rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun_r, inv_r.clock_eq] at this
                  rcases hlat with h1 | rfl
                  · rw [inv''.clock_eq] at this; omega
                  · simp [Machines.Rfc.latest] at this; rw [inv''.clock_eq] at this; omega
                exact ⟨s'', out', es_w, q'', hemit, by rw [h60]; exact hout'_len, hrun_w, hbw, haw, huw, hdw,
                  fun e he => (htw e he).imp id (fun h => by rw [h, hmax_s3]), inv'', hsol'', hclk_q'',
                  by rw [hmax_s3]; exact hcl_w, hnd_w⟩)
            exact ⟨by dsimp only; rw [h60]; omega, by dsimp only; rw [h60]; omega, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩
    · -- Branch A3: `s1.now < s3.due`, check `arp_due` / `request_header`
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge_due)] at hprep_prefix
      by_cases hlt_arp : s1.now < s3.arp_due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
        exact hfinish_none inv3 hsol3 hclk3 hs3_now ⟨rfl, rfl, rfl, rfl, fun h => Or.inr h⟩ hclean13 hprep_prefix hrun13
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
        obtain ⟨o_r, s4, hreq, hs4_f, inv4, hsome_r, -⟩ := request_header_spec inv3
        rw [hreq] at hprep_prefix
        cases o_r with
        | none =>
          have hsol4 : SolicitAtInv s4 := by rw [hs4_f]; exact hsol3
          exact hfinish_none inv4 hsol4 hclk3 (by rw [hs4_f]; exact hs3_now)
            (by rw [hs4_f]; exact ⟨rfl, rfl, rfl, rfl, fun h => Or.inr h⟩)
            (fun hcl => by rw [hs4_f]; exact hclean13 hcl) hprep_prefix hrun13
        | some hd_r =>
          obtain ⟨rfl, hs4_eq, idx, hwanted, hidx_lt⟩ := hsome_r _ rfl
          rw [hs4_eq] at hprep_prefix
          have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
          obtain ⟨es_all, qf, -, hrel', hat, hon, -, -, -, -⟩ :=
            finish_topRel hrun hkept inv hrun13 (xs := [])
              (by simpa [Machines.Calls.tookBelow] using hb13)
              (by simpa [Machines.Calls.tookAbove] using ha13)
              (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
              (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
              ht13 inv3 hsol3 hclk3 hclean13
          have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
          intro hd' hhd; cases hhd
          obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent ⟨MIN_FRAME, (), 0#usize⟩ hrel_h (by dsimp only; rw [h60]; omega)
            (fun f s_scr back hscr s'' out' hemit => by
              have hlt_due : s3.now.val < s3.due.val := by
                have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
                dsimp only [s1] at this; rw [hs3_now]; omega
              obtain ⟨len', -, -, -, -, -, -, -, -, hrl', -, -, -, -, -, -⟩ :=
                LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
              have hlen0 : len'.val = 0 := nd_ready_len_zero_of_lt_due inv3 hsol3 hlt_due len' hrl'
              have hrl_0 : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
                rw [hrl']; congr 1; exact UScalar.eq_of_val_eq hlen0
              have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
              change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
              unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
              rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)]
              obtain ⟨lenx, dadx, _, _, _, hdadx, _, _, _, hlenx, _, _, _, _, _, hiffx⟩ :=
                LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
              have hl0 : lenx.val = 0 := by rw [hrl_0, ok.injEq] at hlenx; rw [← hlenx]; rfl
              have hdx : dadx.val = s3.nd.own_len.val := (Iff.mp hiffx hl0).1
              have hnx : ¬ (dadx < s3.nd.own_len) := by
                intro h; have : dadx.val < s3.nd.own_len.val := h; omega
              rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)]
              unfold fictionet_layer_link.Link.drop_unsent
              rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
                hrl_0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq, hs4_eq, Std.bind_ok]
              have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
                have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                  simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
                scalar_tac
              simp only [uncurry_apply_pair, core.option.Option.is_some, ↓reduceIte, lift, Std.bind_ok,
                ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
              rw [hscr, Std.bind_ok]
              simp only [uncurry_apply_pair]
              have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
                rw [emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hemit
              change (do let (self3, _) ← linkLayer.emit s3 s3.now s_scr; ok self3) = ok s''
              rw [hemit_now, Std.bind_ok]; rfl)
            (fun q_r hrun_r inv_r hsol_r _ out hout_len => by
              obtain ⟨s'', out', es_w, q'', hwr, hout'_len, hrun_w, hbw, haw, huw, hdw, htw, inv'', hs''_nd, hcl_w, hnd_w⟩ :=
                write_request_preserves_nd inv_r idx hwanted hidx_lt out (by rw [← h60]; exact hout_len)
              have hsol'' : SolicitAtInv s'' := solicitAtInv_of_rsFields (congrArg rsFields hs''_nd) hsol_r
              have hlt_due : s3.now.val < s3.due.val := by
                have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
                dsimp only [s1] at this; rw [hs3_now]; omega
              have hwnr_f : discovery.Link.write_nd_ready Mem s3 s3.now out = ok (false, s3, out) := by
                obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl', -, -, -, -, -, hiff0⟩ :=
                  LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
                obtain ⟨hdad_eq, hns_eq, hrs_f⟩ :=
                  hiff0.mp (nd_ready_len_zero_of_lt_due inv3 hsol3 hlt_due len' hrl')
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
                  (at_of_time_eq htw)
                rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun_r, inv_r.clock_eq] at this
                rcases hlat with h1 | rfl
                · omega
                · simp [Machines.Rfc.latest] at this; omega
              exact ⟨s'', out', es_w, q'', hemit, by rw [h60]; exact hout'_len, hrun_w, hbw, haw, huw, hdw,
                fun e he => (htw e he).imp id (fun h => by rw [h, hmax_s3]), inv'', hsol'', hclk_q'',
                by rw [hmax_s3]; exact hcl_w, hnd_w⟩)
          exact ⟨by dsimp only; rw [h60]; omega, by dsimp only; rw [h60]; omega, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩
  · -- Branch B: `ready < s3.owed_len`, emit queued ARP reply or queued ND NA!
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at hprep_prefix
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have h8 : s3.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
    have hidx_spec : ∃ idx : Usize, ring_at s3.owed_start ready 8#usize = ok idx ∧
        idx.val = (s3.owed_start.val + ready.val) % 8 ∧ idx.val < 8 := by
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize
        (by rw [h8v]; exact inv3.owed_start_lt)
        (by rw [h8v]; have := inv3.owed_len_le; omega) (by decide)
      rw [h8v] at hidxv
      exact ⟨idx, hidx, hidxv, by rw [hidxv]; exact Nat.mod_lt _ (show 0 < 8 by decide)⟩
    obtain ⟨idx, hidx, hidx_mod, hidx_lt⟩ := hidx_spec
    have hidx_len : idx.val < s3.owed.to_slice.length := by
      rw [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt
    obtain ⟨item, hitem_ok, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx hidx_len)
    obtain ⟨n_len, hn_ok, -, hn_le1514, hn_arp, hn_nd⟩ := LinkLayerNdWire.owed_len_of_spec item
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
      finish_topRel hrun hkept inv hrun13 (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13)
        (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu13])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, hd13])
        ht13 inv3 hsol3 hclk3 hclean13
    have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
    refine ⟨some { len := n_len, requested := (), least := 0#usize }, s3, es_all, hprep_ow, hrel_h, hat, ?_, fun hc => by cases hc⟩
    intro hd' hhd; cases hhd
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp =>
        have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
        rw [hn60]; simp [MIN_FRAME]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        have hout_mem : out_nd ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) :=
          List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive hout_mem
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.2.1
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent { len := n_len, requested := (), least := 0#usize } hrel_h hn_le96
      (fun f s_scr back hscr s'' out' hemit => by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)]
        unfold fictionet_layer_link.Link.drop_unsent
        rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), mem_owed_ref, Std.bind_ok]
        dsimp only
        rw [h8, hidx, Std.bind_ok, hitem_ok, Std.bind_ok, hn_ok, Std.bind_ok]
        have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
        rw [hscr, Std.bind_ok]
        simp only [uncurry_apply_pair]
        have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
          rw [emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hemit
        change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
        rw [hemit_now, Std.bind_ok]; rfl)
      (fun q_r hrun_r inv_r hsol_r hfresh_r out hout_len => by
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
                refine ⟨{ q_r.arp with owed := rest_o }, q_r.nd.missedDeadline, ?_, rfl, rfl, (fun _ _ _ hc => by cases hc), Or.inr inv_r.bareIp_false⟩
                exact ⟨o, rest_o, hq_ow, henc, rfl⟩
              have hunres_le : unresolvedCount (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) < 8 := by
                have := inv_r.unresolved_owed_lt
                rw [hring'']; conv_lhs at this => rw [hsplit]
                simp only [unresolvedCount, List.countP_append, List.countP_cons, Bool.false_eq_true, ↓reduceIte] at this ⊢
                omega
              have hs''_addr : s''.address = s3.address := by rw [hs''_eq]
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
              have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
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
              exact ⟨s'', out', [ev], q'', hemit, by rw [hn60, h60]; exact hout'_len, runs_single hstep_r,
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                inv'', hsol'', by change q_r.arp.clock = _; rw [inv_r.clock_eq, hmax_s3],
                fun hcl => by
                  rw [hmax_s3] at hcl ⊢
                  exact cleanAt_of_nd_eq hcl (le_refl _)
                    (by change { q_r.nd with missedDeadline := false } = q_r.nd; exact nd_with_missed_false hcl.1) hcl.1
                    (by rw [hs''_eq]) howed_nds'',
                fun e he _ t a opts ip icmp r w heq => by
                  simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩
        | Nd out_nd =>
          have hring_nd : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some (.Nd out_nd) := by
            rwa [hitem_case] at hring_get
          have hknown : out_nd.target_link = .Known := by
            have h := hready_at hready_lt
            rw [hring_nd] at h; exact h
          have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
            List.mem_of_getElem? hring_nd
          obtain ⟨hany, hunic, -⟩ := hpruned3 out_nd hmem_nd
          have hcache_eq : ∀ a, q_r.nd.cache a = q3.nd.cache a := fun a => by
            rw [inv_r.cache_eq, inv3.cache_eq]
          have hunic_r : _root_.Link.Nd.isMulticast (ip6Of out_nd.destination) = false →
              ∃ en, q_r.nd.cache (ip6Of out_nd.destination) = some en ∧
                en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out_nd.to) := by
            intro hnmc; rw [hcache_eq]; exact hunic hknown hnmc
          obtain ⟨pl, hpl, hn_val⟩ := hn_nd out_nd hitem_case
          obtain ⟨s'', out', sol, reply, opts, ip, icmp, r, q'', hpop, -, hwrite, hout'_len, hstep_na, inv''⟩ :=
            LinkLayerNdWire.owed_na_emit_spec inv_r ready out hready_lt out_nd hring_nd hknown hany hunic_r
              ⟨pl, hpl, by rw [← hn_val]; exact hout_len⟩
          obtain ⟨_, s''_p, hpop_p, -, -, hs''_eq, -, -⟩ :=
            pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
          rw [hpop, ok.injEq, Prod.mk.injEq] at hpop_p
          obtain ⟨-, rfl⟩ := hpop_p
          have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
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
          have hclean_na : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
            emit_frame_step_preserves_cleanAt hstep_na rfl rfl rfl rfl rfl inv''
          exact ⟨s'', out', [ev], q'', hemit, by change out'.val.length = n_len.val; rw [hout'_len]; exact hout_len,
            runs_single hstep_na,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            fun e he => by
              simp only [List.mem_singleton] at he; subst he
              exact Or.inr (by rw [hmax_s3]; rfl),
            inv'', hsol'', by rw [(step_clock hstep_na).2, hmax_s3],
            by rw [hmax_s3]; exact hclean_na,
            fun e he _ t a opts ip icmp r w heq => by
              simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩)
    exact ⟨hn_le1514, hn_le1514, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩

/-- `MeetsRfc.wake` for `ArrayLink`. -/
theorem link_wake_spec {c : _root_.Link.Calls.Config}
    {s l h} (hrel : TopRel c s l h) :
    ∃ w : U64, linkLayer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨q, hrun, -, inv, -, -⟩ := hrel
  exact LinkLayerProgress.wake_spec inv hrun

/-- Shared burst-decrease proof for `emit` and `unsent` after `prepare = ok (some hd, s')`. -/
private theorem prepare_some_burst_lt {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (now : U64)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : linkLayer.prepare s now = ok (some hd, s')) :
    (∀ out s'' out', out.length = hd.len.val →
      linkLayer.emit s' now out = ok (s'', out') →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s) ∧
    (∀ f s'',
      linkLayer.unsent s' now f = ok s'' →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s ∨
      (LinkLayerWakeProgress.linkBurst s'' ≤ LinkLayerWakeProgress.linkBurst s ∧
        LinkLayerWakeProgress.dadRetryRank s'' < LinkLayerWakeProgress.dadRetryRank s)) := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hb1 : LinkLayerWakeProgress.linkBurst s1 = LinkLayerWakeProgress.linkBurst s :=
    LinkLayerWakeProgress.linkBurst_advance_eq s now1
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  obtain ⟨s2, q2, htm, inv2, hsol2, hs2_now, hb2, hr2⟩ : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      StateInv c s2 q2 ∧ SolicitAtInv s2 ∧ s2.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s2 ≤ LinkLayerWakeProgress.linkBurst s1 ∧
      LinkLayerWakeProgress.dadRetryRank s2 ≤ LinkLayerWakeProgress.dadRetryRank s1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -⟩ := deps.timers_spec inv1 hge
      exact ⟨s2, q2, htm, inv2, (timers_now_solicit htm).2 hsol1, hs2n,
        (LinkLayerWakeProgress.linkBurst_timers_le inv1 hge htm).1,
        (LinkLayerWakeProgress.linkBurst_timers_le inv1 hge htm).2.2.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, q.at now1.val, rfl, inv1, hsol1, rfl, le_refl _, le_refl _⟩
  change (do let self2 ← (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at hprep
  simp only [htm, bind_tc_ok, Std.bind_ok] at hprep
  obtain ⟨s3, q3, hpr, inv3, hsol3, hs3_now, hb3, hr3⟩ : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      StateInv c s3 q3 ∧ SolicitAtInv s3 ∧ s3.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s2 ∧
      LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s2 := by
    by_cases hpos : s2.owed_len > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
      have h2n : s1.now = s2.now := hs2_now.symm; rw [h2n]
      obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, hs3n, -⟩ := deps.prune_owed_spec inv2
      exact ⟨s3, q3, hpr, inv3, (prune_owed_now_solicit hpr).2 hsol2, hs3n.trans hs2_now,
        (LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).1,
        (LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
      exact ⟨s2, q2, rfl, inv2, hsol2, hs2_now, le_refl _, le_refl _⟩
  rw [hpr, Std.bind_ok] at hprep
  have hb3_le : LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s := by omega
  have hr1 : LinkLayerWakeProgress.dadRetryRank s1 = LinkLayerWakeProgress.dadRetryRank s := rfl
  have hr3_le : LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s := by omega
  obtain ⟨ready, hready, hready_le, hready_prev, hready_at⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok] at hprep
  have hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (now > s3.now) := by intro h; have : s3.now.val < now.val := h; rw [hs3_now] at this; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : ready = s3.owed_len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep
    by_cases hge_due : s1.now >= s3.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge_due)] at hprep
      obtain ⟨len, dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl, hlen_le86, hdad_l, hns_l, hrs_l, h0_l, hiff0⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hrl, Std.bind_ok] at hprep
      by_cases hpos : len > 0#usize
      · -- Branch A1: ND ready frame
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨hhd_eq, hs'_eq⟩ := hprep
        cases hhd_eq; subst hs'_eq
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by rw [hs3_now]; exact hrl
        have hdad_s3 : discovery.Link.ready_dad Mem s3 s3.now = ok dad := by rw [hs3_now]; exact hdad
        have hns_s3 : discovery.Link.ready_ns Mem s3 s3.now = ok ns := by rw [hs3_now]; exact hns
        have hrs_s3 : discovery.Link.ready_rs Mem s3 s3.now = ok rs := by rw [hs3_now]; exact hrs
        have hemit_lt : ∀ out s'' out', linkLayer.emit s3 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hemit
          obtain ⟨⟨b_nd, s_nd, o_nd⟩, hwnr, hemit⟩ := bind_ok_elim hemit
          unfold discovery.Link.write_nd_ready at hwnr
          rw [hdad_s3, Std.bind_ok] at hwnr
          obtain ⟨dad', hdad', hdad_le, hdad_found, -⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨ns', src', hsrc', hns', hns_le, hns_found, -⟩ := LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
          rw [hsrc, ok.injEq] at hsrc'; subst hsrc'; rw [hns_s3, ok.injEq] at hns'; subst hns'
          obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s3 s3.now
          rw [hrs_s3, ok.injEq] at hrs'; subst hrs'
          by_cases h1 : dad < s3.nd.own_len
          · have h1v : dad.val < s3.nd.own_len.val := h1
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hwnr
            obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
            obtain ⟨rfl, rfl, rfl⟩ := hwnr
            simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
            obtain ⟨rfl, rfl⟩ := hemit
            obtain ⟨o, ho, hst, hsent, -⟩ := hdad_found h1v
            have hlt := emit_dad_burst_lt inv3 dad out o1' h1v o ho hst hsent hem
            omega
          · have h1v : dad.val = s3.nd.own_len.val := by
              have : ¬ dad.val < s3.nd.own_len.val := fun h => h1 h; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns_s3, Std.bind_ok,
              LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok] at hwnr
            by_cases h2 : ns < 8#usize
            · have h2v : ns.val < 8 := h2
              rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hwnr
              obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
              obtain ⟨rfl, rfl, rfl⟩ := hwnr
              simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, rfl⟩ := hemit
              obtain ⟨-, n, hn, hns_p⟩ := hns_found h2v
              have hlt := emit_ns_burst_lt inv3 ns out o1' h2v n hn hns_p hem
              omega
            · have h2v : ns.val = 8 := by have : ¬ ns.val < 8 := fun h => h2 h; omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h2), hrs_s3, Std.bind_ok] at hwnr
              cases hrs_val : rs with
              | false => exfalso; have h0v := h0_l h1v h2v hrs_val; have : 0 < len.val := hpos; omega
              | true =>
                rw [hrs_val] at hwnr; simp only [↓reduceIte] at hwnr
                obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
                obtain ⟨rfl, rfl, rfl⟩ := hwnr
                simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
                obtain ⟨rfl, rfl⟩ := hemit
                have hlt := emit_rs_burst_lt out o1' (hrs_iff.mp hrs_val) hem
                omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
          hdad_s3, Std.bind_ok] at huns
        by_cases h1d : dad < s3.nd.own_len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1d)] at huns
          have h1v : dad.val < s3.nd.own_len.val := h1d
          obtain ⟨dad', hdad', -, hfound, -⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨o, ho, hst, hsent, -, hpass⟩ := hfound h1v
          obtain ⟨hlb, hrr⟩ := dad_refused_burst inv3 dad h1v o ho hst hsent hpass huns
          exact Or.inr ⟨by omega, by omega⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1d)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
          hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hpos)] at huns
        have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok len (by omega)
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
        rw [hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : linkLayer.emit s3 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
      · -- Branch A2: `len = 0`, `due := next_due`, ARP request
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hprep
        obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd_ok, Std.bind_ok] at hprep
        let s3d : ArrayLink := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := stateInv_with_due inv3 hd_bound
        have hb3d : LinkLayerWakeProgress.linkBurst s3d = LinkLayerWakeProgress.linkBurst s3 :=
          LinkLayerWakeProgress.linkBurst_with_due_eq s3 d
        by_cases hlt_arp : s1.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep
          obtain ⟨o_r, s4, hreq, -, -, hsome_r, -⟩ := request_header_spec inv3d
          rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
          obtain ⟨rfl, hs4_s3d, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
          subst hs4_s3d
          have hlen0 : len.val = 0 := by have : ¬ 0 < len.val := fun h => hpos h; omega
          have hrl_d0 : discovery.Link.nd_ready_len Mem s3d s3d.now = ok 0#usize := by
            have h0 : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
              rw [hs3_now, hrl]; congr 1; exact UScalar.eq_of_val_eq hlen0
            exact nd_ready_len_zero_with_due s3 d s3.now inv3.own_len_le h0
          have hadv3d : fictionet_layer_link.Link.advance Mem s3d now = ok s3d := by
            rw [advance_spec]
            have hnot : ¬ (now > s3d.now) := by intro h; have : s3.now.val < now.val := h; rw [hs3_now] at this; omega
            simp only [hnot, ↓reduceIte]
          obtain ⟨ready_d, hready_d, hready_d_le, -, hready_d_at⟩ :=
            LinkLayerProgress.ready_owed_offset_spec s3d inv3d.owed_start_lt inv3d.owed_len_le
          have hready_d_eq : ready_d = s3d.owed_len := by
            by_contra hne
            have hlt_d : ready_d.val < s3.owed_len.val := by
              have : ready_d.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
              change ready_d.val ≤ s3.owed_len.val at hready_d_le; omega
            obtain ⟨out_p, hget_p, hres_p⟩ := hready_prev ready_d.val (by rw [hreq_eq]; exact hlt_d)
            have hat := hready_d_at hlt_d
            change (match (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready_d.val]? with
              | some (Owed.Arp _) => True | some (Owed.Nd out) => out.target_link = .Known | none => False) at hat
            rw [hget_p] at hat; dsimp only at hat; rw [hres_p] at hat; cases hat
          have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready Mem s3d s3d.now out = ok (false, s3d, out) := by
            intro out
            obtain ⟨len', dad', ns', src', rs', hdad', hns', hsrc', hrs', hrl', -, -, -, -, -, hiff0'⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s3d s3d.now inv3d.own_len_le
            rw [hrl_d0, ok.injEq] at hrl'; subst hrl'
            obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp rfl
            unfold discovery.Link.write_nd_ready
            rw [hdad', Std.bind_ok]
            have h1 : ¬ (dad' < s3d.nd.own_len) := fun h => by have : dad'.val < s3d.nd.own_len.val := h; omega
            have h2 : ¬ (ns' < 8#usize) := fun h => by have : ns'.val < 8 := h; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
              LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
              hrs', Std.bind_ok, hrs_f]; simp
          have hemit_lt : ∀ out s'' out', linkLayer.emit s3d now out = ok (s'', out') →
              LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
            intro out s'' out' hemit
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3d now out = _ at hemit
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
            rw [hadv3d, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
              hwnr_f out, Std.bind_ok] at hemit
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
            have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
            omega
          refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
          have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
          have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3d now f = _ at huns
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
          rw [hadv3d, Std.bind_ok, hready_d, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq)] at huns
          obtain ⟨lenx, dadx, _, _, _, hdadx, _, _, _, hlenx, _, _, _, _, _, hiffx⟩ :=
            LinkLayerNdWire.nd_ready_len_spec s3d s3d.now inv3d.own_len_le
          have hl0 : lenx.val = 0 := by rw [hrl_d0, ok.injEq] at hlenx; rw [← hlenx]; rfl
          have hdx : dadx.val = s3d.nd.own_len.val := (Iff.mp hiffx hl0).1
          have hnx : ¬ (dadx < s3d.nd.own_len) := by
            intro h; have : dadx.val < s3d.nd.own_len.val := h; omega
          rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
          unfold fictionet_layer_link.Link.drop_unsent at huns
          rw [ite_eq_left_of_eq_true _ _ (eq_true hready_d_eq),
            hrl_d0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq, Std.bind_ok] at huns
          have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
            have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
              simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
            scalar_tac
          obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
          rw [ho_eq] at huns
          simp only [uncurry_apply_pair, core.option.Option.is_some, ↓reduceIte, lift, Std.bind_ok,
            ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
          rw [hscr, Std.bind_ok] at huns
          simp only [uncurry_apply_pair] at huns
          obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
          simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
          have hem' : linkLayer.emit s3d now s_scr = ok (s2', out2') := by
            rw [← emit_eq_at_now s3d now (by change now.val ≤ s3.now.val; rw [hs3_now]; exact hnow_le_now1)]; exact hem
          exact Or.inl (hemit_lt s_scr s2' out2' hem')
    · -- Branch A3: `s1.now < s3.due`, ARP request
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge_due)] at hprep
      by_cases hlt_arp : s1.now < s3.arp_due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep
        obtain ⟨o_r, s4, hreq, -, -, hsome_r, -⟩ := request_header_spec inv3
        rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
        obtain ⟨rfl, hs4_s3, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
        rw [hs4_s3] at hreq ⊢
        have hlt_due : s3.now.val < s3.due.val := by
          have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
          dsimp only [s1] at this; rw [hs3_now]; omega
        obtain ⟨len', dad', ns', src', rs', hdad', hns', hsrc', hrs', hrl', -, -, -, -, -, hiff0'⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
        have hlen0 : len'.val = 0 := nd_ready_len_zero_of_lt_due inv3 hsol3 hlt_due len' hrl'
        have hrl_0 : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
          rw [hrl']; congr 1; exact UScalar.eq_of_val_eq hlen0
        obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp hlen0
        have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready Mem s3 s3.now out = ok (false, s3, out) := by
          intro out
          unfold discovery.Link.write_nd_ready
          rw [hdad', Std.bind_ok]
          have h1 : ¬ (dad' < s3.nd.own_len) := fun h => by have : dad'.val < s3.nd.own_len.val := h; omega
          have h2 : ¬ (ns' < 8#usize) := fun h => by have : ns'.val < 8 := h; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
            LinkLayerNdWire.nd_cache_len_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
            hrs', Std.bind_ok, hrs_f]; simp
        have hemit_lt : ∀ out s'' out', linkLayer.emit s3 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
            hwnr_f out, Std.bind_ok] at hemit
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
          have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
          omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
        have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
        have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at huns
        obtain ⟨lenx, dadx, _, _, _, hdadx, _, _, _, hlenx, _, _, _, _, _, hiffx⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
        have hl0 : lenx.val = 0 := by rw [hrl_0, ok.injEq] at hlenx; rw [← hlenx]; rfl
        have hdx : dadx.val = s3.nd.own_len.val := (Iff.mp hiffx hl0).1
        have hnx : ¬ (dadx < s3.nd.own_len) := by
          intro h; have : dadx.val < s3.nd.own_len.val := h; omega
        rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
          hrl_0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq, Std.bind_ok] at huns
        have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
        rw [ho_eq] at huns
        simp only [uncurry_apply_pair, core.option.Option.is_some, ↓reduceIte, lift, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
        rw [hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : linkLayer.emit s3 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
  · -- Branch B: queued `owed` entry popped
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), array_as_ref_eq, Std.bind_ok] at hprep
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have h8 : s3.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
    rw [h8] at hprep
    obtain ⟨idx, hidx, hidx_mod, hidx_lt⟩ : ∃ idx : Usize, ring_at s3.owed_start ready 8#usize = ok idx ∧
        idx.val = (s3.owed_start.val + ready.val) % 8 ∧ idx.val < 8 := by
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize
        (by rw [h8v]; exact inv3.owed_start_lt)
        (by rw [h8v]; have := inv3.owed_len_le; omega) (by decide)
      rw [h8v] at hidxv
      exact ⟨idx, hidx, hidxv, by rw [hidxv]; exact Nat.mod_lt _ (show 0 < 8 by decide)⟩
    rw [hidx, Std.bind_ok] at hprep
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
    rw [hitem, Std.bind_ok] at hprep
    obtain ⟨n_len, hn_ok, -, -, hn_arp, -⟩ := LinkLayerNdWire.owed_len_of_spec item
    rw [hn_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨hhd_eq, hs'_eq⟩ := hprep
    cases hhd_eq; subst hs'_eq
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some item := by
      unfold ringElems
      rw [List.getElem?_map, List.getElem?_range hready_lt, Option.map_some]
      congr 1
      rw [← hidx_mod, LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitemv.symm
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp =>
        have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
        rw [hn60]; simp [MIN_FRAME]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        have hout_mem : out_nd ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) :=
          List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive hout_mem
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.2.1
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    have hemit_lt : ∀ out s'' out', linkLayer.emit s3 now out = ok (s'', out') →
        LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
      intro out s'' out' hemit
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _ at hemit
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
      rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at hemit
      obtain ⟨item', s_pop, hpop, -, hs_pop_len, hs_pop_eq, hsplit, hring_pop⟩ :=
        pop_owed_spec s3 ready inv3.owed_start_lt inv3.owed_len_le hready_lt
      rw [hpop, Std.bind_ok] at hemit
      have hs''_pop : s'' = s_pop := by
        cases item' with
        | Arp _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
        | Nd _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
      rw [hs''_pop]
      have hcore_le : LinkLayerWakeProgress.coreWakeRank s_pop ≤ LinkLayerWakeProgress.coreWakeRank s3 := by
        have hnd_eq : s_pop.nd = s3.nd := by rw [hs_pop_eq]
        have hunres_le : LinkLayerProgress.unresolvedNoCacheCount s_pop ≤ LinkLayerProgress.unresolvedNoCacheCount s3 := by
          unfold LinkLayerProgress.unresolvedNoCacheCount
          rw [hring_pop, hnd_eq]
          conv_rhs => rw [hsplit]
          simp only [List.countP_append, List.countP_cons]
          omega
        have hkn_le : LinkLayerWakeProgress.knownNdCount s_pop ≤ LinkLayerWakeProgress.knownNdCount s3 := by
          unfold LinkLayerWakeProgress.knownNdCount
          rw [hring_pop]
          conv_rhs => rw [hsplit]
          simp only [List.countP_append, List.countP_cons]
          omega
        unfold LinkLayerWakeProgress.coreWakeRank
        rw [hnd_eq]; omega
      have hrest_eq : LinkLayerWakeProgress.dadUnsentCount s_pop = LinkLayerWakeProgress.dadUnsentCount s3 ∧
          LinkLayerWakeProgress.rsBurst s_pop = LinkLayerWakeProgress.rsBurst s3 ∧
          LinkLayerWakeProgress.arpBurst s_pop = LinkLayerWakeProgress.arpBurst s3 := by
        unfold LinkLayerWakeProgress.dadUnsentCount LinkLayerWakeProgress.rsBurst LinkLayerWakeProgress.arpBurst
        rw [hs_pop_eq]; exact ⟨rfl, rfl, rfl⟩
      have hlt_s3 : LinkLayerWakeProgress.linkBurst s_pop < LinkLayerWakeProgress.linkBurst s3 := by
        unfold LinkLayerWakeProgress.linkBurst
        rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2, hs_pop_len]; omega
      exact Nat.lt_of_lt_of_le hlt_s3 hb3_le
    refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _ at huns
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
    rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at huns
    unfold fictionet_layer_link.Link.drop_unsent at huns
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), mem_owed_ref, Std.bind_ok, h8] at huns
    dsimp only at huns
    rw [hidx, Std.bind_ok, hitem, Std.bind_ok, hn_ok, Std.bind_ok] at huns
    have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
      scalar_tac
    obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok n_len hn_le96
    simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
    rw [hscr, Std.bind_ok] at huns
    simp only [uncurry_apply_pair] at huns
    obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
    simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
    have hem' : linkLayer.emit s3 now s_scr = ok (s2', out2') := by
      rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
    exact Or.inl (hemit_lt s_scr s2' out2' hem')

/-- `MeetsRfc.progress` for `ArrayLink` (all 6 clauses: `rank` + per-instant `burst`). -/
theorem link_progress_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c) :
    ∃ (rank burst : ArrayLink → Nat),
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
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        TopRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        TopRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        linkLayer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨deps.rank, fun s => LinkLayerWakeProgress.linkBurst s * 147573952589676412928 +
    LinkLayerWakeProgress.dadRetryRank s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `pull = .Taken` is impossible!
    intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · -- Clause 2: `pull = .Nothing` never increases `rank`
    intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv, hsol, -⟩ := hrel
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
    by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull; exact le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
      obtain ⟨p, s1, -, -, hpo, -, -, -, -, -, -, -, -, -, -, -, hrank⟩ :=
        pull_owed_spec deps inv hsol now
      rw [hpo, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      exact hrank rfl
  · -- Clause 3: `prepare = none` never increases `rank`
    intro s l h now s' hrel hprep
    obtain ⟨q, -, -, inv, -, -⟩ := hrel
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
    have hrk1 : deps.rank s1 ≤ deps.rank s := deps.rank_advance_le s now1 hle
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at hprep
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
    rw [advance_spec, Std.bind_ok] at hprep
    obtain ⟨s2, q2, htm, inv2, hs2_now, hrk2⟩ : ∃ s2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        StateInv c s2 q2 ∧ s2.now = now1 ∧ deps.rank s2 ≤ deps.rank s1 := by
      by_cases hge : s1.now >= s1.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -, -, -, -, -, -, hrk2⟩ :=
          deps.timers_spec inv1 hge
        exact ⟨s2, q2, htm, inv2, hs2n, hrk2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
        exact ⟨s1, q.at now1.val, rfl, inv1, rfl, le_refl _⟩
    change (do let self2 ← (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1); _) = _ at hprep
    simp only [htm, bind_tc_ok, Std.bind_ok] at hprep
    obtain ⟨s3, q3, hpr, inv3, hrk3_fn⟩ : ∃ s3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        StateInv c s3 q3 ∧
        ((∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          out.target_link = .Resolve) → deps.rank s3 ≤ deps.rank s2) := by
      by_cases hpos : s2.owed_len > 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
        have : s1.now = s2.now := hs2_now.symm; rw [this]
        obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, -, -, -, -, -, -, -, hrk3, -⟩ :=
          deps.prune_owed_spec inv2
        exact ⟨s3, q3, hpr, inv3, hrk3⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
        exact ⟨s2, q2, rfl, inv2, fun _ => le_refl _⟩
    rw [hpr, Std.bind_ok] at hprep
    obtain ⟨ready, hready, hready_le, hready_prev, -⟩ :=
      LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
    rw [hready, Std.bind_ok] at hprep
    have hready_eq_len : ready = s3.owed_len := by
      by_contra hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), array_as_ref_eq, Std.bind_ok] at hprep
      have hlt_r : ready.val < s3.owed_len.val := by
        have : ready.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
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
      obtain ⟨n, hn, -, -, -, -⟩ := LinkLayerNdWire.owed_len_of_spec item
      rw [hn, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    have hall_res : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
        out.target_link = .Resolve := by
      intro out hout
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hout
      have hj_lt : j < ready.val := by
        rw [hready_eq_len]; simp only [ringElems, List.length_map, List.length_range] at hj; exact hj
      obtain ⟨out', hget', hres'⟩ := hready_prev j hj_lt
      rw [List.getElem?_eq_getElem hj] at hget'
      rw [hget] at hget'; cases hget'; exact hres'
    have hrk3 : deps.rank s3 ≤ deps.rank s2 := hrk3_fn hall_res
    obtain ⟨s3d, inv3d, hrk3d, hreq_branch⟩ : ∃ s3d, StateInv c s3d q3 ∧
        deps.rank s3d ≤ deps.rank s3 ∧
        (if s1.now < s3d.arp_due then ok (none, s3d)
          else fictionet_layer_link.Link.request_header Mem s3d) = ok (none, s') := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hready_eq_len)] at hprep
      by_cases hge : s1.now >= s3.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hprep
        obtain ⟨len, -, -, -, -, -, -, -, -, hrl, -, -, -, -, -, -⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        rw [hrl, Std.bind_ok] at hprep
        by_cases hpos : len > 0#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hprep
          obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
          rw [hd_ok, Std.bind_ok] at hprep
          exact ⟨{ s3 with due := d }, stateInv_with_due inv3 hd_bound,
            deps.rank_next_due_le inv3.own_len_le hd_ok, hprep⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hprep
        exact ⟨s3, inv3, le_refl _, hprep⟩
    by_cases hlt_a : s1.now < s3d.arp_due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_a), ok.injEq, Prod.mk.injEq] at hreq_branch
      obtain ⟨-, rfl⟩ := hreq_branch
      exact Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_a)] at hreq_branch
      exact Nat.le_trans (deps.rank_request_header_none_le inv3d hreq_branch)
        (Nat.le_trans hrk3d (Nat.le_trans hrk3 (Nat.le_trans hrk2 hrk1)))
  · -- Clause 4: polling at finite wake `w` makes progress
    intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, -, inv, hsol, -⟩ := hrel
    rw [clock_eq_max hrun inv now] at hhalf ⊢
    exact deps.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  · -- Clause 5: `emit` strictly decreases `linkBurst`, so the burst
    intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨q, -, -, inv, hsol, -⟩ := hrel
    have hlt := (prepare_some_burst_lt deps now hd inv hsol hprep).1 out s'' out' hout hemit
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    omega
  · -- Clause 6: `unsent` decreases `linkBurst`, or keeps it and lowers `dadRetryRank`
    intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨q, -, -, inv, hsol, -⟩ := hrel
    have hb := LinkLayerWakeProgress.dadRetryRank_lt s''
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd inv hsol hprep).2 f s'' huns with hlt | ⟨hle, hrr⟩
    · omega
    · omega

/-- Full `Machines.Calls.MeetsRfc` theorem for `ArrayLink` on `Medium.Ethernet`, parameterized by `TopDeps c`. -/
theorem link_meets_rfc_inner (c : _root_.Link.Calls.Config) (deps : TopDeps c) :
    Machines.Calls.MeetsRfc linkTakes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading _root_.Link.Calls.linkMaxFrame
      (fun _ _ => True) (fun _ _ => True) (TopRel c)
      _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown := by
  rw [← linkReading_eq_core]
  exact
    { kept := fun ⟨_, _, hkept, _, _, _⟩ => hkept
      arrive := fun now b hrel => by
        obtain ⟨a, s', ha, hh, hdisj⟩ := link_arrive_spec deps now b hrel
        rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · exact ⟨a, s', ha, hh, Or.inr h2⟩
      call := fun now call hadm hrel => link_call_spec deps now call hadm hrel
      pull := fun now hrel => link_pull_spec deps now hrel
      header := fun rq hrel => link_header_spec deps rq hrel
      want := fun now rq hrel => link_want_spec deps now rq hrel
      prepare := fun now hrel => link_prepare_spec deps now hrel
      unblocked := fun hrel => ⟨_, rfl, hrel⟩
      wake := fun hrel => link_wake_spec hrel
      progress := link_progress_spec deps }

/-! ## Section 5: `#rfc_acceptance`- and `#stack_shape`-clean top-level theorem -/

/-- Top-level `#stack_shape`-clean refinement theorem for `Link.new`, covering both
`Medium.Ethernet` and `Medium.Ip` pass-through. -/
theorem link_meets_rfc_of_deps
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (seed : Std.U64)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address seed = ok (some s₀))
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps c) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address seed
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            fictionet_layer_link.nd.REACHABLE_TIME_MS))
        _root_.Link.Calls.linkReading
        _root_.Link.Calls.linkMaxFrame
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown := by
  cases medium with
  | Ip =>
    rw [linkTakes_macro_eq, linkApi_macro_eq]
    exact ⟨LinkLayerBareIp.BareIpRel _,
      LinkLayerBareIp.new_ok_bare_ip_rel config arenas address seed s₀ start,
      LinkLayerBareIp.bare_ip_meets_rfc _⟩
  | Ethernet =>
    obtain ⟨individual, -, hsol_max, hrm_fn, q₀, hrun₀, hkept₀, inv₀⟩ :=
      new_ok_refines_eth config arenas address seed s₀ start
    obtain ⟨rm, st', hsam, -⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
      (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
    have hrm_eq : s₀.nd.reachable_ms = rm := hrm_fn rm st' hsam
    have hcfg_eq : linkCfg address individual s₀.nd.reachable_ms.val =
        _root_.Link.Calls.linkLayerConfig address seed false nd.sample_from KEEP_MS nd.REACHABLE_TIME_MS := by
      rw [hrm_eq]
      exact linkCfg_eq_linkLayerConfig address seed individual rm st' hsam
    have hq0_eq : q₀ = _root_.Link.Calls.State.initial (linkCfg address individual s₀.nd.reachable_ms.val) := by
      generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun₀
      cases hrun₀ with
      | nil h => exact h
      | snoc _ _ => simp at hl
    have hsol₀ : SolicitAtInv s₀ := fun h => absurd hsol_max h
    have hfresh₀ : ∀ ea ∈ q₀.arp.table,
        q₀.arp.clock < ea.2 + (linkCfg address individual s₀.nd.reachable_ms.val).station.timeout := by
      intro ea hea; rw [hq0_eq] at hea; simp [_root_.Link.Calls.State.initial] at hea
    rw [← hcfg_eq, linkTakes_macro_eq, linkApi_macro_eq]
    exact ⟨TopRel (linkCfg address individual s₀.nd.reachable_ms.val),
      ⟨q₀, hrun₀, hkept₀, inv₀, hsol₀, hfresh₀⟩,
      link_meets_rfc_inner _ (hdeps _)⟩

end LinkLayerTop

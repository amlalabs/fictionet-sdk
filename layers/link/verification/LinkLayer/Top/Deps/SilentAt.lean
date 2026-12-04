import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `silentAt_step_preserves_not_overdue`. -/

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
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hstep
    exact ⟨hnm, hnod, hnd_own, hmatch⟩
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
    by_cases hfull : (r.2.contains .addressUnreachable &&
        c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) = true
    · simp only [r] at hfull
      simp only [_root_.Link.Calls.NdState.applyNud, hfull, ↓reduceIte]
      exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩
    · simp only [r] at hfull
      simp only [_root_.Link.Calls.NdState.applyNud, hfull, ↓reduceIte]
      by_cases hfailed : r.2.contains .addressUnreachable = true
      all_goals
        simp only [r] at hfailed
        simp only [hfailed, ↓reduceIte]
        cases ev <;>
          exact ⟨hm_false m hm, hnud_both.1, hnd_own, hnud_both.2⟩
  | resolve t0 a =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    obtain ⟨-, -, -, hca, -, -, -, -, m, hm, rfl⟩ := hstep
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

end LinkLayerTop

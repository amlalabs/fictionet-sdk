import RouterProofs.Top.RecordingBase
import RouterProofs.Top.Invariant
import RouterProofs.Top.Answers
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Table.FindExpiry
import RouterProofs.Effect.Table.Count
import RouterProofs.Effect.Table.Waiting
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.PlacesUsedSettle
import FictionetRouter.Groups.table_Table_report
import FictionetRouter.Groups.table_Table_may_tell
import Library

/-! # Top-level `RecordingTableContract` and port-frame bridge

Discharges all nine fields of `Recording.RecordingTableContract` directly from
`Keeps` on ports and routes using the Lane 1 `Effect/Table/*` frame lemmas and
Lane 4's unconditional `Effect.Interface.used_unanswered_frame`, together with
reusable port-frame helpers (`at_mut_frame_ok`, `ports_inv_of_onlyMeta`,
`used_set_ip_addrs_device_mtu`, `portMade_link_inv`, `portsMade_link_inv`)
shared with `Top/BridgeInvSimple`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Package `Effect.Interface.at_mut_ok` into `Table.AtMutFrame`. -/
theorem at_mut_frame_ok {D : Type} (s : Slice (interface.Port D)) (p : Usize) :
    ∃ (o : Option (interface.Used D))
      (at_back : Option (interface.Used D) → Slice (interface.Port D)),
      interface.at_mut s p = ok (o, at_back) ∧ Table.AtMutFrame s p o at_back := by
  obtain ⟨cur, back, hok, hcur, hrest⟩ := Effect.Interface.at_mut_ok s p
  exact ⟨cur, back, hok,
    fun o' => (hrest o').1,
    fun o' j hj => (hrest o').2.2 j hj,
    fun o' => (hrest o').2.1,
    hcur⟩

/-- Metadata-only port updates preserve every recorded device log. -/
theorem portsExtends_of_onlyMeta {D : Type}
    {ps1 ps2 : List (interface.Port (Recorded D))}
    (h : Table.PortsOnlyMeta ps1 ps2) :
    Recording.PortsExtends ps1 ps2 := by
  refine ⟨h.1.symm, fun i hi => ?_⟩
  have hi2 : i < ps2.length := h.1.symm ▸ hi
  have hmi := h.2 i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] at hmi
  dsimp only at hmi
  unfold Recording.PortExtends
  cases h1 : ps1[i].used with
  | none =>
    cases h2 : (ps2[i]'hi2).used with
    | none => trivial
    | some u2 => rw [h1, h2] at hmi; cases hmi
  | some u1 =>
    cases h2 : (ps2[i]'hi2).used with
    | none => rw [h1, h2] at hmi; cases hmi
    | some u2 =>
      rw [h1, h2] at hmi
      dsimp only at hmi ⊢
      rw [hmi.1]
      exact Recording.RecExtends.refl u1.device

/-- Metadata-only port updates preserve `PortInv` across the port list. -/
theorem ports_inv_of_onlyMeta {D : Type} {MTU : Usize}
    {ps1 ps2 : List (interface.Port D)}
    (h : Table.PortsOnlyMeta ps1 ps2)
    (hinv : ∀ p ∈ ps1, PortInv MTU p) :
    ∀ p ∈ ps2, PortInv MTU p := by
  intro p hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  have hm := h.2 j
  rw [hj] at hm
  cases h1 : ps1[j]? with
  | none => rw [h1] at hm; cases hm
  | some p1 =>
    rw [h1] at hm
    dsimp only at hm
    intro u hu
    cases h1u : p1.used with
    | none => rw [h1u, hu] at hm; cases hm
    | some u1 =>
      rw [h1u, hu] at hm
      dsimp only at hm
      have h1inv := hinv p1 (List.mem_of_getElem? h1) u1 h1u
      rw [hm.2.2.1, hm.2.1]
      exact h1inv

/-- Unconditional frame lemma: `Used::set_ip_addrs` leaves `device_mtu` unchanged. -/
theorem used_set_ip_addrs_device_mtu {D : Type _} {self after : interface.Used D}
    {now : U64} {cidrs : Slice IpCidr} {ok_ : Bool}
    (h : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    after.device_mtu = self.device_mtu := by
  have hwd : ∀ (u u' : interface.Used D) a,
      interface.Used.withdraw u now a = ok u' → u'.device_mtu = u.device_mtu := by
    intro u u' a hrun
    unfold interface.Used.withdraw at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    rfl
  have hins : ∀ (u u' : interface.Used D) a b,
      interface.Used.install u now a b = ok u' → u'.device_mtu = u.device_mtu := by
    intro u u' a b hrun
    unfold interface.Used.install at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    rfl
  have hrep0 : ∀ (old new : Slice fictionet_core.addresses.Cidr)
      (u : interface.Used D) (at_ : Usize),
      Counted.OkThen (interface.Used.replace_loop0 u now old new at_)
        (fun u' => u'.device_mtu = u.device_mtu) := by
    intro old new
    apply interface.Used.replace_loop0.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        Counted.OkThen (f u at_) (fun u' => u'.device_mtu = u.device_mtu))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [Counted.okThen_iff]
      intro u' hrun
      dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have hu1_eq : u1.device_mtu = u.device_mtu := by
          cases b with
          | true => simp only [↓reduceIte] at hu1; obtain rfl := Library.ok_inj hu1; rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hu1; exact hwd u u1 addr hu1
        have hu2_eq : u2.device_mtu = u1.device_mtu := by
          cases o with
          | none => obtain rfl := Library.ok_inj hu2; rfl
          | some anycast =>
            obtain ⟨b1, _, hu2⟩ := Library.bind_ok_inv hu2
            cases b1 with
            | true => simp only [↓reduceIte] at hu2; obtain rfl := Library.ok_inj hu2; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hu2
              obtain ⟨b2, _, hu2⟩ := Library.bind_ok_inv hu2
              cases b2 with
              | true => simp only [↓reduceIte] at hu2; obtain rfl := Library.ok_inj hu2; rfl
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hu2; exact hwd u1 u2 anycast hu2
        exact (((Counted.okThen_iff _ _).mp (ih u2 at1) u' hrun)).trans (hu2_eq.trans hu1_eq)
      · obtain rfl := Library.ok_inj hrun; rfl
  have hrep1 : ∀ (old new : Slice fictionet_core.addresses.Cidr)
      (u : interface.Used D) (at_ : Usize),
      Counted.OkThen (interface.Used.replace_loop1 u now old new at_)
        (fun u' => u'.device_mtu = u.device_mtu) := by
    intro old new
    apply interface.Used.replace_loop1.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        Counted.OkThen (f u at_) (fun u' => u'.device_mtu = u.device_mtu))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [Counted.okThen_iff]
      intro u' hrun
      dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have hu1_eq : u1.device_mtu = u.device_mtu := by
          split at hu1
          · exact hins u u1 addr false hu1
          · obtain rfl := Library.ok_inj hu1; rfl
        have hu2_eq : u2.device_mtu = u1.device_mtu := by
          cases o with
          | none => obtain rfl := Library.ok_inj hu2; rfl
          | some anycast =>
            obtain ⟨b2, _, hu2⟩ := Library.bind_ok_inv hu2
            cases b2 with
            | true => simp only [↓reduceIte] at hu2; obtain rfl := Library.ok_inj hu2; rfl
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hu2; exact hins u1 u2 anycast true hu2
        exact (((Counted.okThen_iff _ _).mp (ih u2 at1) u' hrun)).trans (hu2_eq.trans hu1_eq)
      · obtain rfl := Library.ok_inj hrun; rfl
  unfold interface.Used.set_ip_addrs at h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
  | some _ =>
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨u1, hrep, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hbcast, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
        have hu1 : u1.device_mtu = self.device_mtu := by
          unfold interface.Used.replace at hrep
          obtain ⟨old, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨new, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r1, hr1, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r2, hr2, hrep⟩ := Library.bind_ok_inv hrep
          obtain rfl := Library.ok_inj hrep
          exact ((Counted.okThen_iff _ _).mp (hrep1 old new r1 0#usize) r2 hr2).trans
            ((Counted.okThen_iff _ _).mp (hrep0 old new self 0#usize) r1 hr1)
        unfold interface.Used.answer_broadcasts at hbcast
        obtain ⟨⟨_, _⟩, _, hbcast⟩ := Library.bind_ok_inv hbcast
        simp only [Std.uncurry_apply_pair] at hbcast
        obtain ⟨_, _, hbcast⟩ := Library.bind_ok_inv hbcast
        obtain ⟨_, _, hbcast⟩ := Library.bind_ok_inv hbcast
        obtain rfl := Library.ok_inj hbcast
        exact hu1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl

/-- Unconditional port-metadata frame for `Table::may_tell`. -/
theorem may_tell_onlyMeta {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (orig : rules.Origin)
    {b : Bool} {t' : table.Table Ports Routes}
    (h : table.Table.may_tell portRoom routeRoom t orig = ok (b, t')) :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.may_tell at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  cases orig with
  | Host =>
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, ht'⟩ := Library.ok_pair_inj h2
    rw [← ht']
    exact Table.portsOnlyMeta_refl _
  | Port port =>
    obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, all_back, _, at_back, _, _, _, ho0, hpm0, hback0⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => at_mut_frame_ok s' port)
    obtain ⟨ho_eq, hback_eq⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
    cases o with
    | none =>
      obtain ⟨_, ht'⟩ := Library.ok_pair_inj h2
      have hbk : (back none).ports = all_back (at_back none) :=
        congrArg table.Table.ports (congrFun hback_eq none)
      rw [← ht', hbk]
      obtain ⟨_, hlen, hne, heq⟩ := hback0 none
      exact Table.portsOnlyMeta_of_write ho0 hlen hne heq (Or.inl rfl)
    | some used =>
      obtain ⟨⟨_, l⟩, _, h3⟩ := Library.bind_ok_inv h2
      simp only [Std.uncurry_apply_pair] at h3
      obtain ⟨_, ht'⟩ := Library.ok_pair_inj h3
      have hbk : (back (some { used with limit := l })).ports =
          all_back (at_back (some { used with limit := l })) :=
        congrArg table.Table.ports (congrFun hback_eq (some { used with limit := l }))
      rw [← ht', hbk]
      obtain ⟨_, hlen, hne, heq⟩ := hback0 (some { used with limit := l })
      exact Table.portsOnlyMeta_of_write ho0 hlen hne heq
        (Or.inr ⟨used, { used with limit := l }, ho_eq.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Unconditional port-metadata frame for `Table::report`. -/
theorem report_onlyMeta {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (orig : rules.Origin)
    (seen : header.Seen) (rep : message.Report) (mtu : Usize)
    (out : Array U8 1280#usize)
    {o : Option Usize} {t' : table.Table Ports Routes} {out' : Array U8 1280#usize}
    (h : table.Table.report portRoom routeRoom t orig seen rep mtu out = ok (o, t', out')) :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.report at h
  obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h1
    rw [← ht']
    exact Table.portsOnlyMeta_refl _
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never =>
      obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h2
      rw [← ht']
      exact Table.portsOnlyMeta_refl _
    | Hop _ =>
      obtain ⟨osrc, _, h3⟩ := Library.bind_ok_inv h2
      cases osrc with
      | none =>
        obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h3
        rw [← ht']
        exact Table.portsOnlyMeta_refl _
      | some _ =>
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨b1, t1⟩, hmt, h5⟩ := Library.bind_ok_inv h4
        simp only [Std.uncurry_apply_pair] at h5
        have hmeta := may_tell_onlyMeta hPorts routeRoom t orig hmt
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h5
          rw [← ht']
          exact hmeta
        | true =>
          simp only [↓reduceIte] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨⟨o1, _⟩, _, h7⟩ := Library.bind_ok_inv h6
          simp only [Std.uncurry_apply_pair] at h7
          cases o1 with
          | none =>
            obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h7
            rw [← ht']
            exact hmeta
          | some len =>
            dsimp only at h7
            by_cases hle : len <= mtu
            · rw [ite_eq_left hle] at h7
              obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h7
              rw [← ht']
              exact hmeta
            · rw [ite_eq_right hle] at h7
              obtain ⟨_, ht', _⟩ := Library.ok_triple_inj h7
              rw [← ht']
              exact hmeta

/-- Discharges all nine fields of `Recording.RecordingTableContract` from
`Keeps portRoom portsIn` and `Keeps routeRoom routesIn`. -/
theorem recordingTableContract {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) :
    Recording.RecordingTableContract portRoom routeRoom portsIn where
  port_mut_none := fun t port back h => by
    obtain ⟨_, all_back, _, at_back, _, _, _, ho0, hpm0, hback0⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => at_mut_frame_ok s' port)
    obtain ⟨_, hback_eq⟩ := Library.ok_pair_inj (h.symm.trans hpm0)
    have hbk : (back none).ports = all_back (at_back none) :=
      congrArg table.Table.ports (congrFun hback_eq none)
    rw [hbk]
    obtain ⟨_, hlen, hne, heq⟩ := hback0 none
    exact portsExtends_of_onlyMeta (Table.portsOnlyMeta_of_write ho0 hlen hne heq (Or.inl rfl))
  port_mut_some := fun t port u back h u' hrec => by
    obtain ⟨_, all_back, _, at_back, _, _, _, ho0, hpm0, hback0⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => at_mut_frame_ok s' port)
    obtain ⟨ho_eq, hback_eq⟩ := Library.ok_pair_inj (h.symm.trans hpm0)
    have hbk : (back (some u')).ports = all_back (at_back (some u')) :=
      congrArg table.Table.ports (congrFun hback_eq (some u'))
    rw [hbk]
    obtain ⟨_, hlen, hne, heq⟩ := hback0 (some u')
    refine ⟨hlen.symm, fun i hi => ?_⟩
    have hi2 : i < (portsIn (all_back (at_back (some u')))).length := hlen.symm ▸ hi
    have hget1 : (portsIn t.ports)[i]? = some (portsIn t.ports)[i] := List.getElem?_eq_getElem hi
    have hget2 : (portsIn (all_back (at_back (some u'))))[i]? =
        some ((portsIn (all_back (at_back (some u'))))[i]'hi2) := List.getElem?_eq_getElem hi2
    by_cases hj : i = port.val
    · subst hj
      rw [hget1, hget2, Option.map_some] at heq
      have hp2 := Option.some.inj heq
      unfold Recording.PortExtends
      rw [hp2]
      cases hu1 : (portsIn t.ports)[port.val].used with
      | none => trivial
      | some u0 =>
        rw [hget1, Option.bind_some, hu1] at ho0
        have hu_eq : u = u0 := Option.some.inj (ho_eq.trans ho0)
        subst hu_eq
        exact hrec
    · have hne_i := hne i hj
      rw [hget1, hget2] at hne_i
      rw [Option.some.inj hne_i]
      exact Recording.PortExtends.refl _
  advance := fun t now _ _ h => by
    rw [(Table.advance_frame portRoom routeRoom t now h).1]
    exact Recording.PortsExtends.refl _
  find_expiry := fun t t' h => by
    rw [(Table.find_expiry_frame portRoom hRoutes t t' h).1]
    exact Recording.PortsExtends.refl _
  count := fun t orig e _ h => by
    obtain ⟨_, hc, hmeta, _⟩ :=
      Table.count_frame hPorts routeRoom t orig e (fun s p => at_mut_frame_ok s p)
    obtain rfl := Library.ok_inj (h.symm.trans hc)
    exact portsExtends_of_onlyMeta hmeta
  one_waits := fun t orig _ h => by
    obtain ⟨_, hw, hmeta, _⟩ := Table.one_waits_frame hPorts routeRoom t orig
      (fun s p => by obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok s p; exact ⟨n, hn⟩)
      (fun s p => at_mut_frame_ok s p)
    obtain rfl := Library.ok_inj (h.symm.trans hw)
    exact portsExtends_of_onlyMeta hmeta
  one_goes := fun t orig _ h => by
    obtain ⟨_, hw, hmeta, _⟩ := Table.one_goes_frame hPorts routeRoom t orig
      (fun s p => by obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok s p; exact ⟨n, hn⟩)
      (fun s p => at_mut_frame_ok s p)
    obtain rfl := Library.ok_inj (h.symm.trans hw)
    exact portsExtends_of_onlyMeta hmeta
  report := fun t orig seen rep mtu out _ _ _ h =>
    portsExtends_of_onlyMeta (report_onlyMeta hPorts routeRoom t orig seen rep mtu out h)
  unanswered := fun u ms _ _ h => by
    rw [Effect.Interface.used_unanswered_frame u ms h]
    exact Recording.RecExtends.refl u.device

/-- Any port produced by `PortMade` satisfies `PlacesLinkInv` on its link,
given `Link::call` preservation at `now = 0`. -/
theorem portMade_link_inv {D : Type} {driver : fictionet_stack.device.Device D}
    {new : NewPort D} {port : interface.Port (Recorded D)} {steps : Nat}
    (hcall : ∀ l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l 0#u64 call = ok (ans, l') →
      PlacesLinkInv l')
    (hmade : PortMade driver new (some port) steps) :
    ∀ used, port.used = some used → PlacesLinkInv used.link := by
  generalize ho : (some port : Option (interface.Port (Recorded D))) = o at hmade
  cases hmade with
  | unused => obtain rfl := Option.some.inj ho; intro _ h; cases h
  | @used device set addrs result _ _ _ hrun =>
    cases result with
    | Err _ => cases ho
    | Ok _ =>
      obtain rfl := Option.some.inj ho
      have hnat := ok_of_counted
        (Counted.interface.Port.new.erase (recording driver) (.new device) set.hardware set.random addrs)
        hrun
      obtain ⟨u0, hu0, hlinv⟩ :=
        Effect.Interface.port_new_inv (recording driver) (.new device) set.hardware set.random addrs
          hcall hnat
      intro used hused
      have heq : u0 = used := Option.some.inj (hu0.symm.trans hused)
      subst heq; exact hlinv

/-- Every port in a list produced by `PortsMade` satisfies `PlacesLinkInv`. -/
theorem portsMade_link_inv {D : Type} {driver : fictionet_stack.device.Device D}
    {newPorts : List (NewPort D)} {made : List (interface.Port (Recorded D))} {steps : Nat}
    (hcall : ∀ l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l 0#u64 call = ok (ans, l') →
      PlacesLinkInv l')
    (hmade : PortsMade driver newPorts (some made) steps) :
    ∀ p ∈ made, ∀ used, p.used = some used → PlacesLinkInv used.link := by
  generalize ho : (some made : Option (List (interface.Port (Recorded D)))) = o at hmade
  induction hmade generalizing made with
  | none => obtain rfl := Option.some.inj ho; intro _ hm; cases hm
  | @next _ _ port ports _ _ one _ ih =>
    cases port with
    | none => simp at ho
    | some p =>
      cases ports with
      | none => simp at ho
      | some ps =>
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at ho
        subst ho
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hmem
        · exact portMade_link_inv hcall one
        · exact ih rfl q hmem

/-- Two chains starting at the same head yield the same slot list. -/
theorem queue_chain_det {MTU : Usize} {slots : List (memory.Slot MTU)} {head : Usize}
    {xs ys : List Nat} (h1 : Queue.Chain slots head xs) (h2 : Queue.Chain slots head ys) :
    xs = ys := by
  induction h1 generalizing ys with
  | nil _ => cases h2 with | nil _ => rfl | cons _ _ => omega
  | cons _ _ ih => cases h2 with | nil _ => omega | cons _ t2 => exact congrArg _ (ih t2)

/-- Split a chain at any interior element `a`. -/
theorem queue_chain_split_after {MTU : Usize} :
    ∀ {slots : List (memory.Slot MTU)} {head : Usize} {pre suf : List Nat} {a : Nat},
      Queue.Chain slots head (pre ++ a :: suf) →
      ∃ ha : a < slots.length, Queue.Chain slots (slots[a]'ha).next suf
  | _, _, [], _, _, hc => by
    simp only [List.nil_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons lt tail => obtain ⟨rfl, rfl⟩ := List.cons.inj hxs; exact ⟨lt, tail⟩
  | _, _, _ :: _, _, _, hc => by
    simp only [List.cons_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons _ tail => obtain ⟨_, rfl⟩ := List.cons.inj hxs; exact queue_chain_split_after tail

/-- An in-bounds head begins a nonempty chain. -/
theorem queue_chain_cons_of_lt {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat}
    (hc : Queue.Chain slots head xs) (hlt : head.val < slots.length) :
    ∃ suf, xs = head.val :: suf ∧ Queue.Chain slots (slots[head.val]'hlt).next suf := by
  cases hc with | nil _ => omega | cons _ tail => exact ⟨_, rfl, tail⟩

/-- Removing `place` from `xs` leaves a sublist `ys ⊆ xs`. -/
theorem queue_placeIn_sub {MTU : Usize} {xs ys : List Nat} {sl : List (memory.Slot MTU)}
    {place : queue.Place} (h : Queue.PlaceIn sl xs place ys) : ∀ i ∈ ys, i ∈ xs := by
  cases h with
  | head _ => intro i hi; exact List.mem_cons_of_mem _ hi
  | after _ _ =>
    intro i hi; simp only [List.mem_append, List.mem_cons] at hi ⊢
    rcases hi with hp | rfl | hs
    · exact Or.inl hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr hs))

/-- A valid `PlaceIn` points to a member of the waiting chain. -/
theorem queue_placeIn_at_mem {MTU : Usize} {xs ys : List Nat} {sl : List (memory.Slot MTU)}
    {place : queue.Place} (h : Queue.PlaceIn sl xs place ys) : place.at.val ∈ xs := by
  cases h with | head _ => exact List.mem_cons_self .. | after _ _ => simp

end RouterProofs.Top

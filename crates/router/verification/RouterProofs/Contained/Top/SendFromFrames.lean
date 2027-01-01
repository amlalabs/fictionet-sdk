import RouterProofs.Contained.Packets.Cuts
import RouterProofs.Contained.Top.SimpleCalls
import RouterProofs.Contained.Link.Contract
import RouterProofs.Effect.Places.Config
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Queue.Slot
import Library

/-! # Contracts, frames, and pure helpers for `Contained.Top.SendFrom`

Defines `LinkHeaderContract`, `SlotSendReady`, `AllSlotsReady`,
`SendRecordDelta`, `SendTableFrame`, `SendViewFrame`, `SendQueueFrame`,
`SendRouterFrame`, `SendFromLoopPost`, `SendWaitingPost`, `drop_for_meta`,
and pure `View.Way`, `Piece`, and slice-framing helpers. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Contained.Packets
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## Pure `View`, `Piece`, slice-framing, and recording helpers -/

/-- `View.Way` depends only on `ports`, `routes`, and `inForce` on `routes`. -/
theorem view_way_congr_inForce {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes)
    (hinf : ∀ r ∈ v1.routes, inForce v1.now r = inForce v2.now r)
    {source : rules.Origin} {made : Bool} {a : Octets} {hop : rules.Hop} :
    v1.Way source made a hop → v2.Way source made a hop := by
  have hat : ∀ p s, v1.At p s ↔ v2.At p s := fun _ _ => by simp only [View.At, hp]
  have hhas : ∀ p x n, v1.Has p x n ↔ v2.Has p x n := fun _ _ _ => by simp only [View.Has, hat]
  have hmine : ∀ s x, v1.Mine s x ↔ v2.Mine s x := fun _ _ => by simp only [View.Mine, hhas]
  have hnear : ∀ p x n, v1.Near p x n ↔ v2.Near p x n := fun _ _ _ => by simp only [View.Near, hhas]
  have hbcast : ∀ p x, v1.Broadcast p x ↔ v2.Broadcast p x := fun _ _ => by simp only [View.Broadcast, hhas]
  have hba : ∀ x, v1.BroadcastAnywhere x ↔ v2.BroadcastAnywhere x := fun _ => by simp only [View.BroadcastAnywhere, hbcast]
  have hleads : ∀ r x, v1.Leads r x ↔ v2.Leads r x := fun r _ => by
    unfold View.Leads; constructor
    · rintro ⟨hm, hi, hset, hcov, hlen⟩
      exact ⟨hr ▸ hm, (hinf r hm).symm.trans hi, (exists_congr (hat r.1.val)).mp hset, hcov, hlen⟩
    · rintro ⟨hm, hi, hset, hcov, hlen⟩
      have hm1 : r ∈ v1.routes := hr.symm ▸ hm
      exact ⟨hm1, (hinf r hm1).trans hi, (exists_congr (hat r.1.val)).mpr hset, hcov, hlen⟩
  have hlong : ∀ r x, v1.Longest r x ↔ v2.Longest r x := fun _ _ => by simp only [View.Longest, hleads, hr]
  have hfar : ∀ s x, v1.Far s x ↔ v2.Far s x := fun _ _ => by simp only [View.Far, hmine]
  intro hw; cases hw with
  | mine h => exact .mine ((hmine ..).mp h)
  | group hc hm => exact .group hc (hm.imp id (hbcast ..).mp)
  | back hc hl ho hm hout => exact .back hc hl (mt (hmine ..).mpr ho) hm hout
  | near hf hne hlg hov ho hout =>
    exact .near ((hfar ..).mp hf) ((hnear ..).mp hne) (fun q m h => hlg q m ((hnear ..).mpr h))
      (fun r h => hov r ((hleads ..).mpr h)) (mt (hba ..).mpr ho) hout
  | route hf hb hov ho hout =>
    exact .route ((hfar ..).mp hf) ((hlong ..).mp hb) (fun q m h => hov q m ((hnear ..).mpr h))
      (mt (hba ..).mpr ho) hout
  | toItself hf hb hov ho hown =>
    exact .toItself ((hfar ..).mp hf) ((hlong ..).mp hb) (fun q m h => hov q m ((hnear ..).mpr h))
      (mt (hba ..).mpr ho) ((hmine ..).mp hown)
  | broadcast hm hb hal hout => exact .broadcast ((hba ..).mp hm) ((hlong ..).mp hb) hal hout
  | groupRoute hm hb hg hout => exact .groupRoute hm ((hlong ..).mp hb) hg hout

/-- `View.Way` depends only on `ports`, `routes`, and `now`. -/
theorem view_way_congr {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes) (hn : v1.now = v2.now)
    {source : rules.Origin} {made : Bool} {a : Octets} {hop : rules.Hop} :
    v1.Way source made a hop → v2.Way source made a hop :=
  view_way_congr_inForce hp hr (fun _ _ => by rw [hn])

/-- Every `Piece` emitted from a `Whole` packet preserves `IsV4`. -/
theorem piece_isV4_iff {p out : Octets} {gone mtu : Nat} {left : Option Nat}
    (hw : Whole p) (hp : Piece p gone mtu out left) : IsV4 out ↔ IsV4 p := by
  have from_frag : ∀ {hdr tail : Octets} {m : Bool} {d : Nat},
      IsV4 p → Fragment p gone d m hdr → (IsV4 (hdr ++ tail) ↔ IsV4 p) := by
    intro hdr tail m d four hfrag
    have hw4 := hw; simp only [Whole, four, ↓reduceIte] at hw4
    have h0 : byte hdr 0 = byte p 0 := hfrag.same 0 (by decide) (by decide)
    have hhl : 0 < hdr.length := by rw [hfrag.length]; omega
    have hbyte : byte (hdr ++ tail) 0 = byte hdr 0 := by
      cases hdr with
      | nil => simp at hhl
      | cons _ _ => simp only [byte, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_zero]
    exact ⟨fun _ => four, fun _ => by unfold IsV4 at four ⊢; rw [hbyte, h0]; exact four⟩
  cases hp with
  | whole _ _ => exact Iff.rfl
  | last four _ _ _ hfrag => exact from_frag four hfrag
  | cut four _ _ _ _ _ hfrag => exact from_frag four hfrag

theorem whole_length_le {p : Octets} (hw : Whole p) : p.length ≤ 65575 := by
  by_cases hv4 : IsV4 p <;> simp only [Whole, hv4, ↓reduceIte] at hw
  · have : byte p 2 < 256 := (p.getD 2 0#u8).hBounds
    have : byte p (2 + 1) < 256 := (p.getD 3 0#u8).hBounds
    unfold pair at hw; omega
  · have : byte p 4 < 256 := (p.getD 4 0#u8).hBounds
    have : byte p (4 + 1) < 256 := (p.getD 5 0#u8).hBounds
    unfold pair at hw; omega

theorem framed_slice_take {out1 s3 s5 : Octets} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ out1.length)
    (hs3 : s3.length = b - a) (hs5 : s5.length = c - b) :
    ((out1.setSlice! a s3).setSlice! b s5).take c = out1.take a ++ s3 ++ s5 := by
  have hlen1 : (out1.setSlice! a s3).length = out1.length := List.length_setSlice! out1 a s3
  have hlen2 : ((out1.setSlice! a s3).setSlice! b s5).length = out1.length := by rw [List.length_setSlice!, hlen1]
  apply List.ext_getElem (by simp only [List.length_take, List.length_append, hlen2, hs3, hs5]; omega)
  intro i hi1 hi2; apply Option.some.inj; rw [← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
  have hic : i < c := by simp only [List.length_take, hlen2] at hi1; omega
  rw [List.getElem?_take_of_lt hic]
  by_cases hia : i < a
  · rw [List.setSlice!_getElem?_prefix _ s5 b i (by omega), List.setSlice!_getElem?_prefix out1 s3 a i hia,
      List.getElem?_append_left (by simp [List.length_take]; omega),
      List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hia]
  · by_cases hib : i < b
    · rw [List.setSlice!_getElem?_prefix _ s5 b i hib,
        List.setSlice!_getElem?_middle out1 s3 a i ⟨by omega, by omega, by omega⟩,
        List.getElem?_append_left (by simp [List.length_take, hs3]; omega),
        List.getElem?_append_right (by rw [List.length_take]; omega)]
      simp only [List.length_take, Nat.min_eq_left (by omega : a ≤ out1.length)]
    · rw [List.setSlice!_getElem?_middle _ s5 b i ⟨by omega, by omega, by rw [hlen1]; omega⟩,
        List.getElem?_append_right (by simp [List.length_take, hs3]; omega)]
      simp only [List.length_append, List.length_take, hs3,
        Nat.min_eq_left (by omega : a ≤ out1.length), show a + (b - a) = b by omega]

theorem slice_fill_zero_eq {s4 s5 : Slice U8}
    (h : core.slice.Slice.fill core.clone.CloneU8 s4 0#u8 = ok s5) : s5.val = List.replicate s4.length 0#u8 := by
  obtain ⟨s5', h', _, hf'⟩ :=
    Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8 (by simp [liftFun1]))
  obtain rfl := Library.ok_inj (h.symm.trans h')
  exact hf'

theorem slice_index_mut_range_spec (s : Slice U8) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.length) :
    ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := a, «end» := b } = ok (sub, back) ∧ sub.length = b.val - a.val ∧
      ∀ sub' : Slice U8, (back sub').val = s.val.setSlice! a.val sub'.val ∧ (back sub').length = s.length := by
  obtain ⟨⟨sub, back⟩, hm, _, hl, hbk⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := a, «end» := b } s (by scalar_tac) h2)
  refine ⟨sub, back, by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact hm, hl, fun sub' => ?_⟩
  rw [hbk sub', Slice.setSlice!_val]
  exact ⟨rfl, by simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]⟩

theorem recording_transmit_inv {D : Type} (driver : fictionet_stack.device.Device D) (r : Recorded D)
    (now : Instant) (len : Usize) {o1 : Option (Slice U8)} {tback : Option (Slice U8) → Recorded D}
    (h : (recording driver).transmit r now len = ok (o1, tback)) :
    ∀ filled, (tback filled).came = r.came ∧ (tback filled).went = r.went ∧
      (tback filled).filled = (filled.map (·.val.take len.val)).getD [] ∧
      (tback filled).refusals = r.refusals + if o1.any (len.val ≤ ·.length) then 0 else 1 := by
  unfold recording at h; dsimp only at h
  obtain ⟨⟨_, _⟩, _, heq⟩ := Library.bind_ok_inv h; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj heq
  intro _; exact ⟨rfl, rfl, rfl, rfl⟩

theorem recording_send_inv {D : Type} (driver : fictionet_stack.device.Device D) (r r' : Recorded D)
    (h : (recording driver).send r = ok r') :
    r'.came = r.came ∧ r'.went = r.went ++ [r.filled] ∧ r'.refusals = r.refusals := by
  unfold recording at h; dsimp only at h
  obtain ⟨_, _, heq⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj heq; exact ⟨rfl, rfl, rfl⟩

theorem port_getElem?_of_bind_some {D : Type} {ps : List (interface.Port D)} {p : Nat}
    {used : interface.Used D} (h : (ps[p]?).bind (·.used) = some used) : ps[p]? = some ⟨some used⟩ := by
  cases hp : ps[p]? with
  | none => rw [hp] at h; cases h
  | some pt => cases pt with | mk u => rw [hp] at h; dsimp only [Option.bind] at h; rw [h]

theorem slot_set_asked_self {MTU : Usize} (s : memory.Slot MTU) (h : s.held.is_asked = true) :
    { s with held := { s.held with is_asked := true } } = s := by
  cases s with | mk _ _ _ _ _ held _ => cases held; simp_all

/-- Slot-by-slot port-list relation parameterized by a relation on `Used`. -/
def PortsRel {D : Type} (Rel : interface.Used D → interface.Used D → Prop) (ps ps' : List (interface.Port D)) : Prop :=
  ps'.length = ps.length ∧ ∀ j : Nat, match ps[j]?, ps'[j]? with
    | some p1, some p2 => match p1.used, p2.used with | some u1, some u2 => Rel u1 u2 | u1, u2 => u1 = u2
    | p1, p2 => p1 = p2

abbrev PortsSameOwn {D : Type} := PortsRel (D := D) (fun u u' => u'.own = u.own ∧ u'.device_mtu = u.device_mtu)
abbrev PortsLinkEq {D : Type} :=
  PortsRel (D := D) (fun u u' => u'.link = u.link ∧ u'.own = u.own ∧ u'.device_mtu = u.device_mtu)

theorem portsRel_refl {D : Type} {Rel : interface.Used D → interface.Used D → Prop}
    (hr : ∀ u, Rel u u) (ps : List (interface.Port D)) : PortsRel Rel ps ps := by
  refine ⟨rfl, fun j => ?_⟩
  cases ps[j]? with
  | none => rfl
  | some pt =>
    cases pt with
    | mk u =>
      cases u with
      | none => rfl
      | some _ => exact hr _

theorem portsRel_mono {D : Type} {R1 R2 : interface.Used D → interface.Used D → Prop}
    (himp : ∀ u u', R1 u u' → R2 u u') {ps ps' : List (interface.Port D)} (h : PortsRel R1 ps ps') : PortsRel R2 ps ps' := by
  refine ⟨h.1, fun j => ?_⟩
  have hj := h.2 j
  cases h1 : ps[j]? <;> cases h2 : ps'[j]? <;> simp only [h1, h2] at hj ⊢
  · exact hj
  · exact hj
  · rename_i p1 p2
    cases u1 : p1.used <;> cases u2 : p2.used <;> simp only [u1, u2] at hj ⊢
    · exact hj
    · exact hj
    · exact himp _ _ hj

theorem portsRel_trans {D : Type} {Rel : interface.Used D → interface.Used D → Prop}
    (ht : ∀ u1 u2 u3, Rel u1 u2 → Rel u2 u3 → Rel u1 u3) {ps1 ps2 ps3 : List (interface.Port D)}
    (h12 : PortsRel Rel ps1 ps2) (h23 : PortsRel Rel ps2 ps3) : PortsRel Rel ps1 ps3 := by
  refine ⟨h23.1.trans h12.1, fun j => ?_⟩
  have m12 := h12.2 j; have m23 := h23.2 j
  cases h1 : ps1[j]? with
  | none =>
    cases h2 : ps2[j]? with
    | none =>
      cases h3 : ps3[j]? with
      | none => rfl
      | some _ => simp only [h2, h3] at m23; cases m23
    | some _ => simp only [h1, h2] at m12; cases m12
  | some p1 =>
    cases h2 : ps2[j]? with
    | none => simp only [h1, h2] at m12; cases m12
    | some p2 =>
      cases h3 : ps3[j]? with
      | none => simp only [h2, h3] at m23; cases m23
      | some p3 =>
        simp only [h1, h2, h3] at m12 m23 ⊢
        cases u1 : p1.used with
        | none =>
          cases u2 : p2.used with
          | none =>
            cases u3 : p3.used with
            | none => rfl
            | some _ => simp only [u2, u3] at m23; cases m23
          | some _ => simp only [u1, u2] at m12; cases m12
        | some x1 =>
          cases u2 : p2.used with
          | none => simp only [u1, u2] at m12; cases m12
          | some x2 =>
            cases u3 : p3.used with
            | none => simp only [u2, u3] at m23; cases m23
            | some x3 =>
              simp only [u1, u2, u3] at m12 m23 ⊢
              exact ht x1 x2 x3 m12 m23

theorem portsRel_of_write {D : Type} {Rel : interface.Used D → interface.Used D → Prop}
    (hrefl : ∀ u, Rel u u) {ps ps' : List (interface.Port D)} {port : Usize} {used used' : interface.Used D}
    (hget : ps[port.val]? = some ⟨some used⟩) (hlen : ps'.length = ps.length)
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?) (heq : ps'[port.val]? = some ⟨some used'⟩)
    (hrel : Rel used used') : PortsRel Rel ps ps' := by
  refine ⟨hlen, fun j => ?_⟩
  by_cases hj : j = port.val
  · subst hj; rw [hget, heq]; exact hrel
  · rw [hne j hj]; exact (portsRel_refl hrefl ps).2 j

theorem portsLinkEq_of_onlyMeta {D : Type} {ps ps' : List (interface.Port D)} (hm : Table.PortsOnlyMeta ps ps') :
    PortsLinkEq ps ps' := portsRel_mono (fun _ _ h => ⟨h.2.1, h.2.2.2.1, h.2.2.1⟩) hm

theorem portsSameOwn_of_onlyMeta {D : Type} {ps ps' : List (interface.Port D)} (hm : Table.PortsOnlyMeta ps ps') :
    PortsSameOwn ps ps' := portsRel_mono (fun _ _ h => ⟨h.2.2.2.1, h.2.2.1⟩) hm

theorem corePortsRel_of_sameOwn {D : Type} {OwnRel : fictionet_layer_ip.given.GivenAddrs → List IpCidr → Prop}
    {ps ps' : List (interface.Port D)} {vports : List (Option PortSet)}
    (hrel : CorePortsRel OwnRel ps vports) (hs : PortsSameOwn ps ps') : CorePortsRel OwnRel ps' vports := by
  refine ⟨hs.1.trans hrel.1, fun j => ?_⟩
  have hr := hrel.2 j; have hm := hs.2 j
  cases h1 : ps[j]? with
  | none =>
    cases h2 : ps'[j]? with
    | none => simp only [h1] at hr; exact hr
    | some _ => simp only [h1, h2] at hm; cases hm
  | some p1 =>
    cases h2 : ps'[j]? with
    | none => simp only [h1, h2] at hm; cases hm
    | some p2 =>
      simp only [h1, h2] at hm
      cases hv : vports[j]? with
      | none => simp only [h1, hv] at hr
      | some vp =>
        simp only [h1, hv] at hr; dsimp only
        cases u1 : p1.used with
        | none =>
          cases u2 : p2.used with
          | none => simp only [u1] at hr; exact hr
          | some _ => simp only [u1, u2] at hm; cases hm
        | some x1 =>
          cases u2 : p2.used with
          | none => simp only [u1, u2] at hm; cases hm
          | some x2 =>
            simp only [u1, u2] at hm
            cases vp with
            | none => simp only [u1] at hr
            | some set => simp only [u1] at hr; dsimp only; rw [hm.1]; exact hr

/-- Device-recording delta across a send call: `came` is unchanged, `went` grows
by `framesBy q sent`, and `refusals` never decreases. -/
structure SendRecordDelta {D : Type} (ps ps' : List (interface.Port (Recorded D))) (sent : List Sent) : Prop where
  came : ∀ q, (recordAt ps' q).1 = (recordAt ps q).1
  went : ∀ q, (recordAt ps' q).2 = (recordAt ps q).2 ++ framesBy q sent
  refusals : ∀ q, refusalsAt ps q ≤ refusalsAt ps' q

theorem sendRecordDelta_refl {D : Type} (ps : List (interface.Port (Recorded D))) : SendRecordDelta ps ps [] :=
  ⟨fun _ => rfl, fun _ => by rw [framesBy_nil, List.append_nil], fun _ => Nat.le_refl _⟩

theorem sendRecordDelta_trans {D : Type} {ps0 ps1 ps2 : List (interface.Port (Recorded D))} {s1 s2 : List Sent}
    (h1 : SendRecordDelta ps0 ps1 s1) (h2 : SendRecordDelta ps1 ps2 s2) : SendRecordDelta ps0 ps2 (s1 ++ s2) :=
  ⟨fun q => (h2.came q).trans (h1.came q), fun q => by rw [h2.went q, h1.went q, framesBy_append, List.append_assoc],
   fun q => Nat.le_trans (h1.refusals q) (h2.refusals q)⟩

theorem sendRecordDelta_of_onlyMeta {D : Type} {ps ps' : List (interface.Port (Recorded D))}
    (hm : Table.PortsOnlyMeta ps ps') : SendRecordDelta ps ps' [] := by
  have heq : ∀ q, recordAt ps' q = recordAt ps q ∧ refusalsAt ps' q = refusalsAt ps q := fun q => by
    have h := hm.2 q; unfold recordAt refusalsAt
    cases h1 : ps[q]? <;> cases h2 : ps'[q]? <;> simp only [h1, h2] at h ⊢
    · exact ⟨trivial, trivial⟩
    · cases h
    · cases h
    · rename_i p1 p2
      cases p1 with
      | mk u1 =>
        cases p2 with
        | mk u2 =>
          cases u1 <;> cases u2 <;> simp only at h ⊢
          · exact ⟨trivial, trivial⟩
          · cases h
          · cases h
          · rw [h.1]; exact ⟨rfl, rfl⟩
  exact ⟨fun q => congrArg Prod.fst (heq q).1, fun q => by rw [(heq q).1, framesBy_nil, List.append_nil],
    fun q => by rw [(heq q).2]⟩

theorem sendRecordDelta_of_write {D : Type} {ps ps' : List (interface.Port (Recorded D))} {port : Usize}
    {used used' : interface.Used (Recorded D)} {sent : List Sent} (hget : ps[port.val]? = some ⟨some used⟩)
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?) (heq : ps'[port.val]? = some ⟨some used'⟩)
    (hcame : used'.device.came = used.device.came) (hwent_at : used'.device.went = used.device.went ++ framesBy port.val sent)
    (hwent_other : ∀ q, q ≠ port.val → framesBy q sent = []) (href : used.device.refusals ≤ used'.device.refusals) :
    SendRecordDelta ps ps' sent := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · by_cases hq : q = port.val
    · subst hq; simp only [recordAt, hget, heq, hcame]
    · simp only [recordAt, hne q hq]
  · by_cases hq : q = port.val
    · subst hq; simp only [recordAt, hget, heq, hwent_at]
    · simp only [recordAt, hne q hq, hwent_other q hq, List.append_nil]
  · by_cases hq : q = port.val
    · subst hq; simp only [refusalsAt, hget, heq]; exact href
    · simp only [refusalsAt, hne q hq]; exact Nat.le_refl _

theorem walkCursor_of_next_eq {MTU : Usize} {slots slots' : List (memory.Slot MTU)} {pre suf : List Nat}
    {next : Option queue.Place} (hlen : slots'.length = slots.length)
    (hnext : ∀ i (h1 : i < slots'.length) (h0 : i < slots.length), (slots'[i]'h1).next = (slots[i]'h0).next)
    (hw : WalkCursor slots pre suf next) : WalkCursor slots' pre suf next := by
  cases hw with
  | done => exact .done
  | head hbef => exact .head (hlen ▸ hbef)
  | @mid _ _ b a hb hlink => exact .mid (hlen.symm ▸ hb) ((hnext b.val (hlen.symm ▸ hb) hb).trans hlink)

theorem heldOfChain_set_at_split {MTU : Usize} {slots : List (memory.Slot MTU)} {silents : Nat → Prop}
    {pre suf : List Nat} {a : Nat} (ha : a < slots.length) (hnd : (pre ++ a :: suf).Nodup) (v : memory.Slot MTU) :
    heldOfChain (slots.set a v) silents (pre ++ a :: suf) =
      heldOfChain slots silents pre ++ [slotKept v (silents a)] ++ heldOfChain slots silents suf := by
  have hsplit := List.nodup_append.mp hnd
  have hpre := heldOfChain_set_of_not_mem (v := v) (slots := slots) (silents := silents)
    (fun hm => hsplit.2.2 a hm a (List.mem_cons_self ..) rfl)
  have hsuf := heldOfChain_set_of_not_mem (v := v) (slots := slots) (silents := silents)
    (List.nodup_cons.mp hsplit.2.1).1
  unfold heldOfChain at hpre hsuf ⊢
  rw [List.map_append, List.map_cons, hpre, hsuf, slotAtKept_of_lt (by simpa [List.length_set] using ha),
    List.getElem_set_self (by simpa [List.length_set] using ha), List.append_assoc, List.singleton_append]

/-! ## `LinkHeaderContract`, `SlotSendReady`, and frames -/

abbrev linkAdvance := fictionet_layer_link.Link.advance placesMem
abbrev linkHeader := fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem
abbrev linkDeferred := fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem
abbrev linkWrap := fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem
abbrev linkWant := fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem
abbrev linkResolving := fictionet_layer_link.Link.resolving placesMem
/-- Port list `ps'` updates port `port` from `used` to `used'` with link `l`,
preserving length, all other ports, `own`, and `device_mtu`. -/
def PortWriteAt {D : Type} (ps ps' : List (interface.Port D)) (port : Usize)
    (used used' : interface.Used D) (l : PLink) : Prop :=
  ps'.length = ps.length ∧ (∀ j, j ≠ port.val → ps'[j]? = ps[j]?) ∧
  ps'[port.val]? = some ⟨some used'⟩ ∧ used'.link = l ∧ used'.own = used.own ∧ used'.device_mtu = used.device_mtu

/-- Active link at `port` in `ps` backs `hop` (`resolving = ok true` or `owes_failure = ok true`). -/
def HopBackedAt {D : Type} (ps : List (interface.Port (Recorded D))) (port : Usize)
    (hop : fictionet_core.addresses.Address) : Prop :=
  ∀ u, (ps[port.val]?).bind (·.used) = some u → Link.HopBacked placesMem u.link hop

/-- Every asked waiting slot in `ids` leaving by `port` has its next hop backed on `port`. -/
def AskedSlotsBacked {D : Type} {MTU : Usize} (ps : List (interface.Port (Recorded D)))
    (slots : List (memory.Slot MTU)) (ids : List Nat) (port : Usize) : Prop :=
  ∀ i ∈ ids, ∀ (hi : i < slots.length),
    (slots[i]'hi).held.is_asked = true →
    ∀ ip, (slots[i]'hi).held.hop = .Port port ip → HopBackedAt ps port ip

private theorem moves_of_unawaitedLookupShrink_aux_sf {R : Type} (rule : rules.Rule R) (p : Nat) :
    ∀ {xs ys : List Lookup}, ys.Sublist xs →
      ∀ (pre : List Lookup) (v : View R),
        v.lookups = pre ++ xs → (v.lookups.map Lookup.hop).Nodup →
        (∀ l ∈ xs, l ∉ ys → l.hop.1 = p ∧ ∀ k ∈ v.held, ¬ k.Asked l.hop) →
        Moves rule v [] { v with lookups := pre ++ ys } := by
  intro xs ys hsub
  induction hsub with
  | slnil =>
    intro pre v hv _ _
    have heq : { v with lookups := pre ++ [] } = v := by
      cases v; dsimp only; congr; simpa only [List.append_nil] using hv.symm
    rw [heq]; exact Moves.none (rule := rule) v
  | cons a _ ih =>
    rename_i l1 l2 hsub'
    intro pre v hv hnd hno
    have hnot : a ∉ l1 := fun hm => by
      have hnd' := hnd; rw [hv, List.map_append, List.map_cons, List.nodup_append] at hnd'
      exact (List.nodup_cons.mp hnd'.2.1).1 (List.mem_map_of_mem (hsub'.subset hm))
    have hno_a := (hno a (List.mem_cons_self ..) hnot).2
    let v1 : View R := { v with lookups := pre ++ l2 }
    have hm1 : Move rule v [] v1 := Move.ends hv hno_a
    have hnd1 : (v1.lookups.map Lookup.hop).Nodup := by
      have : (pre ++ l2).Sublist v.lookups := by
        rw [hv]; exact List.Sublist.append_left (List.sublist_cons_self a l2) pre
      exact (this.map Lookup.hop).nodup hnd
    have hrest := ih pre v1 rfl hnd1 (fun l hl hnl => hno l (List.mem_cons_of_mem _ hl) hnl)
    exact Moves.next hm1 hrest
  | cons_cons a _ ih =>
    rename_i l1 l2 _
    intro pre v hv hnd hno
    have hmv := ih (pre ++ [a]) v (by simpa only [List.append_assoc, List.singleton_append] using hv) hnd
      (fun l hl hnl => hno l (List.mem_cons_of_mem _ hl) (fun hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · rw [hv, List.map_append, List.map_cons, List.nodup_append] at hnd
          exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_map_of_mem hl)
        · exact hnl ht))
    simpa only [List.append_assoc, List.singleton_append] using hmv

theorem moves_of_unawaitedLookupShrink_sf {R : Type} (rule : rules.Rule R) {p : Nat}
    {v : View R} {lookups' : List Lookup}
    (hnd : (v.lookups.map Lookup.hop).Nodup)
    (hshrink : Link.UnawaitedLookupShrink p v lookups') :
    Moves rule v [] { v with lookups := lookups' } :=
  moves_of_unawaitedLookupShrink_aux_sf rule p hshrink.1 [] v rfl hnd hshrink.2

/-- Abstract link-layer contract for `send_from_loop` and `send_waiting` on `port`,
parameterized by a port-list invariant `LinkInv`. -/
structure LinkHeaderContract {D R : Type} (LinkInv : List (interface.Port (Recorded D)) → View R → Prop)
    (port : Usize) : Prop where
  nodup : ∀ {ps v}, LinkInv ps v → (v.lookups.map Lookup.hop).Nodup
  of_meta_and_held : ∀ {ps ps' v} {held' : List Kept},
    LinkInv ps v → PortsLinkEq ps ps' → held'.Sublist v.held → LinkInv ps' { v with held := held' }
  mtu : ∀ {ps v} {used next_hop mtu},
    LinkInv ps v → (ps[port.val]?).bind (·.used) = some used → interface.Used.mtu used next_hop = ok mtu →
    ∃ set dm, v.At port.val set ∧ set.device.ip_mtu = ok dm ∧ dm.val = mtu.val ∧ 68 ≤ mtu.val
  hopBacked_adv_hdr : ∀ {ps v} {used} {ms : U64} {next_hop bytes} {s} {l l1 : PLink},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (s, l1) →
    ∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l1 hop
  now_len_bound : ∀ {ps v} {used} {ms : U64} {next_hop bytes} {l l1 : PLink} {link},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Now link, l1) →
    bytes.val + 14 ≤ Usize.max →
    link.len.val + bytes.val ≤ Usize.max
  now_deferred : ∀ {ps ps' v} {used used'} {ms : U64} {next_hop bytes} {l l1 l2 : PLink} {link},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Now link, l1) →
    linkDeferred l1 ms = ok l2 → PortWriteAt ps ps' port used used' l2 →
    LinkInv ps' v ∧ ∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l2 hop
  now_wrap : ∀ {ps ps' v} {used used'} {ms : U64} {next_hop bytes} {l l1 l2 : PLink} {link}
    {out out1 : Slice U8} {end_ len : Usize} {before others : List Kept} {k : Kept}
    {stop : Octets} {found : rules.Hop} {gone : Nat} {asked : Bool} {left : Option Nat},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Now link, l1) →
    end_.val = link.len.val + bytes.val → len.val = max end_.val link.least.val → len.val ≤ out.length →
    linkWrap l1 ms { next_hop, bytes, tos := 0#u8 } out = ok (l2, out1) →
    PortWriteAt ps ps' port used used' l2 →
    v.held = before ++ k :: others → k.stage = .waits stop found (.Port port next_hop) gone asked →
    out1.length = out.length ∧
    (∀ payload : Octets, payload.length = bytes.val → (IsV4 payload ↔ (octetsOf next_hop).length = 4) →
      v.Frames port.val (octetsOf next_hop) payload
        (out1.val.take link.len.val ++ payload ++ List.replicate (len.val - end_.val) 0#u8)) ∧
    LinkInv ps' { v.went (port.val, octetsOf next_hop) with
      held := before ++ (left.toList.map fun g =>
        { k with stage := .waits stop found (.Port port next_hop) g asked }) ++ others } ∧
    (∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l2 hop)
  wrap_v4_no_later : ∀ {ps v} {used} {ms : U64} {a : Std.Array U8 4#usize} {bytes bytes' : U32}
    {l l1 l2 l3 l4 : PLink} {link} {out out1 : Slice U8},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l →
    linkHeader l { next_hop := .V4 a, bytes, tos := 0#u8 } = ok (.Now link, l1) →
    linkWrap l1 ms { next_hop := .V4 a, bytes, tos := 0#u8 } out = ok (l2, out1) →
    linkAdvance l2 ms = ok l3 →
    linkHeader l3 { next_hop := .V4 a, bytes := bytes', tos := 0#u8 } = ok (.Later, l4) →
    False
  later_no_want : ∀ {ps ps' v} {used used'} {ms : U64} {next_hop bytes} {l l1 : PLink},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Later, l1) →
    PortWriteAt ps ps' port used used' l1 →
    LinkInv ps' v ∧ ∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l1 hop
  later_want : ∀ {ps ps' v} {used used'} {ms : U64} {b1 next_hop bytes} {l l1 l2 : PLink}
    {before others : List Kept} {k : Kept} {stop : Octets} {found : rules.Hop} {gone : Nat},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Later, l1) →
    (Link.HopBacked placesMem l1 next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop)) →
    linkWant l1 ms { next_hop, bytes, tos := 0#u8 } = ok l2 →
    linkResolving l2 next_hop = ok b1 → PortWriteAt ps ps' port used used' l2 →
    v.held = before ++ k :: others → k.stage = .waits stop found (.Port port next_hop) gone false →
    (b1 = true → ∃ lookupsMid lookups',
      Link.UnawaitedLookupShrink port.val v lookupsMid ∧
      { v with lookups := lookupsMid }.Looks (port.val, octetsOf next_hop) lookups' ∧
      LinkInv ps' { v with
        lookups := lookups'
        held := before ++ [{ k with stage := .waits stop found (.Port port next_hop) gone true }] ++ others } ∧
      (∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l2 hop)) ∧
    (b1 = false → LinkInv ps' v ∧
      ∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l2 hop)
  never : ∀ {ps ps' v} {used used'} {ms : U64} {err next_hop bytes} {l l1 : PLink},
    LinkInv ps v → ms.val = v.ms → (ps[port.val]?).bind (·.used) = some used →
    linkAdvance used.link ms = ok l → linkHeader l { next_hop, bytes, tos := 0#u8 } = ok (.Never err, l1) →
    PortWriteAt ps ps' port used used' l1 →
    LinkInv ps' v ∧ ∀ hop, Link.HopBacked placesMem used.link hop → Link.HopBacked placesMem l1 hop

/-- Readiness invariant on a waiting slot `sl` for `send_from` / `send_waiting`,
including the explicit non-overflow IPv4 fragment-offset premise. -/
structure SlotSendReady {R : Type} {MTU : Usize} (v : View R) (sl : memory.Slot MTU) : Prop where
  whole : Whole (slotOctets sl)
  way : v.Way sl.origin sl.held.is_made (Packets.addrOctets sl.held.stop) sl.held.found
  options_framed : IsV4 (slotOctets sl) → Cuts.OptionsFramed ((slotOctets sl).take (headerLength (slotOctets sl)))
  hop_family : ∀ port ip, sl.held.hop = .Port port ip → (IsV4 (slotOctets sl) ↔ (octetsOf ip).length = 4)
  sent_fit : (if IsV4 (slotOctets sl) then headerLength (slotOctets sl) else 0) + sl.held.sent.val ≤ (slotOctets sl).length
  sent_pos : 0 < sl.held.sent.val →
    IsV4 (slotOctets sl) ∧ headerLength (slotOctets sl) + sl.held.sent.val < (slotOctets sl).length ∧
    sl.held.sent.val % 8 = 0 ∧ pair (slotOctets sl) 6 / 0x4000 % 2 = 0
  may_cut_mtu : ∀ port ip set dm, sl.held.hop = .Port port ip → v.At port.val set → set.device.ip_mtu = ok dm →
    (IsV4 (slotOctets sl) →
      (dm.val < (slotOctets sl).length → pair (slotOctets sl) 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets (slotOctets sl) dm.val) ∧
      Packets.SentAligned (slotOctets sl) dm.val sl.held.sent.val) ∧
    (¬ IsV4 (slotOctets sl) → sl.held.sent.val = 0 ∧ (slotOctets sl).length ≤ dm.val)
  hop_port_active : ∀ port ip, sl.held.hop = .Port port ip → ∃ set, v.At port.val set

theorem slotSendReady_congr_view {R : Type} {MTU : Usize} {v1 v2 : View R} {sl : memory.Slot MTU}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes) (hn : v1.now = v2.now) (hs : SlotSendReady v1 sl) :
    SlotSendReady v2 sl :=
  ⟨hs.whole, view_way_congr hp hr hn hs.way, hs.options_framed, hs.hop_family, hs.sent_fit, hs.sent_pos,
   fun p ip set dm hhop hat hm => hs.may_cut_mtu p ip set dm hhop (by simpa [View.At, hp] using hat) hm,
   fun p ip hhop => let ⟨set, hat⟩ := hs.hop_port_active p ip hhop; ⟨set, by unfold View.At at hat ⊢; rw [← hp]; exact hat⟩⟩

theorem slotSendReady_of_metaEq {R : Type} {MTU : Usize} {v : View R} {s0 s1 : memory.Slot MTU}
    (hm : SlotMetaEq s0 s1) (hs : SlotSendReady v s0) : SlotSendReady v s1 := by
  have ho : slotOctets s1 = slotOctets s0 := by unfold slotOctets; rw [hm.octets, hm.len]
  exact ⟨ho ▸ hs.whole, by rw [hm.origin, hm.held]; exact hs.way, ho ▸ hs.options_framed,
    by rw [ho, hm.held]; exact hs.hop_family, by rw [ho, hm.held]; exact hs.sent_fit,
    by rw [ho, hm.held]; exact hs.sent_pos, by rw [ho, hm.held]; exact hs.may_cut_mtu,
    by rw [hm.held]; exact hs.hop_port_active⟩

/-- Every slot in the waiting chain satisfies `SlotSendReady`. -/
def AllSlotsReady {R : Type} {MTU : Usize} (v : View R) (slots : List (memory.Slot MTU)) (waiting : List Nat) : Prop :=
  ∀ i ∈ waiting, ∀ (hi : i < slots.length), SlotSendReady v (slots[i]'hi)

abbrev SlotBaseReady := @SlotSendReady
theorem SlotSendReady.toSendReady {R : Type} {MTU : Usize} {v : View R} {sl : memory.Slot MTU} (h : SlotSendReady v sl) : SlotSendReady v sl := h
theorem SlotSendReady.toBase {R : Type} {MTU : Usize} {v : View R} {sl : memory.Slot MTU} (h : SlotSendReady v sl) : SlotSendReady v sl := h
/-- Packet-level unconditional readiness matching the fields of `SlotSendReady`
for a waiting packet `k` with `k.stage = .waits stop found hop gone asked`. -/
structure KeptWaitBaseReady {R : Type} (v : View R) (k : Kept)
    (stop : Octets) (found hop : rules.Hop) (gone : Nat) : Prop where
  whole : Whole k.octets
  way : v.Way k.source k.made stop found
  options_framed : IsV4 k.octets → Cuts.OptionsFramed (k.octets.take (headerLength k.octets))
  hop_family : ∀ port ip, hop = .Port port ip → (IsV4 k.octets ↔ (octetsOf ip).length = 4)
  sent_fit : (if IsV4 k.octets then headerLength k.octets else 0) + gone ≤ k.octets.length
  sent_pos : 0 < gone →
    IsV4 k.octets ∧ headerLength k.octets + gone < k.octets.length ∧
    gone % 8 = 0 ∧ pair k.octets 6 / 0x4000 % 2 = 0
  may_cut_mtu : ∀ port ip set dm, hop = .Port port ip → v.At port.val set → set.device.ip_mtu = ok dm →
    (IsV4 k.octets →
      (dm.val < k.octets.length → pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets dm.val) ∧
      Packets.SentAligned k.octets dm.val gone) ∧
    (¬ IsV4 k.octets → gone = 0 ∧ k.octets.length ≤ dm.val)
  hop_port_active : ∀ port ip, hop = .Port port ip → ∃ set, v.At port.val set

/-- Every waiting packet in `v.held` satisfies the unconditional readiness fields of `SlotSendReady`. -/
def PollSlotsBaseReady {R : Type} (v : View R) : Prop :=
  ∀ k ∈ v.held, ∀ stop found hop gone asked,
    k.stage = .waits stop found hop gone asked → KeptWaitBaseReady v k stop found hop gone

theorem slotBaseReady_of_kept {R : Type} {MTU : Usize} {v : View R} {sl : memory.Slot MTU} {S : Prop}
    (h : KeptWaitBaseReady v (slotKept sl S) (Packets.addrOctets sl.held.stop) sl.held.found sl.held.hop sl.held.sent.val) :
    SlotBaseReady v sl :=
  ⟨h.whole, h.way, h.options_framed, h.hop_family, h.sent_fit, h.sent_pos, h.may_cut_mtu, h.hop_port_active⟩

theorem keptWaitBaseReady_of_slot {R : Type} {MTU : Usize} {v : View R} {sl : memory.Slot MTU} {S : Prop}
    (h : SlotBaseReady v sl) :
    KeptWaitBaseReady v (slotKept sl S) (Packets.addrOctets sl.held.stop) sl.held.found sl.held.hop sl.held.sent.val :=
  ⟨h.whole, h.way, h.options_framed, h.hop_family, h.sent_fit, h.sent_pos, h.may_cut_mtu, h.hop_port_active⟩

theorem keptWaitBaseReady_congr {R : Type} {v1 v2 : View R} {k : Kept}
    {stop : Octets} {found hop : rules.Hop} {gone : Nat}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes)
    (hinf : ∀ r ∈ v1.routes, inForce v1.now r = inForce v2.now r)
    (h : KeptWaitBaseReady v1 k stop found hop gone) :
    KeptWaitBaseReady v2 k stop found hop gone :=
  ⟨h.whole, view_way_congr_inForce hp hr hinf h.way, h.options_framed, h.hop_family, h.sent_fit, h.sent_pos,
   fun p ip set dm hhop hat hm => h.may_cut_mtu p ip set dm hhop (by unfold View.At at hat ⊢; rw [hp]; exact hat) hm,
   fun p ip hhop => let ⟨set, hat⟩ := h.hop_port_active p ip hhop; ⟨set, by unfold View.At at hat ⊢; rw [← hp]; exact hat⟩⟩

theorem pollSlotsBaseReady_congr {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes)
    (hinf : ∀ r ∈ v1.routes, inForce v1.now r = inForce v2.now r)
    (hheld : v2.held = v1.held) (h : PollSlotsBaseReady v1) : PollSlotsBaseReady v2 :=
  fun k hk stop found hop gone asked hst =>
    keptWaitBaseReady_congr hp hr hinf (h k (hheld ▸ hk) stop found hop gone asked hst)

theorem pollSlotsBaseReady_of_sublist_way {R : Type} {v1 v2 : View R}
    (hp : v1.ports = v2.ports) (hsub : v2.held.Sublist v1.held)
    (hway : ∀ k ∈ v2.held, ∀ stop found hop gone asked,
      k.stage = .waits stop found hop gone asked → v2.Way k.source k.made stop found)
    (h : PollSlotsBaseReady v1) : PollSlotsBaseReady v2 := fun k hk stop found hop gone asked hst =>
  let hb := h k (hsub.subset hk) stop found hop gone asked hst
  ⟨hb.whole, hway k hk stop found hop gone asked hst, hb.options_framed, hb.hop_family, hb.sent_fit, hb.sent_pos,
   fun p ip set dm hhop hat hm => hb.may_cut_mtu p ip set dm hhop (by unfold View.At at hat ⊢; rw [hp]; exact hat) hm,
   fun p ip hhop => let ⟨set, hat⟩ := hb.hop_port_active p ip hhop; ⟨set, by unfold View.At at hat ⊢; rw [← hp]; exact hat⟩⟩

structure SendTableFrame {Ports Routes D : Type} (portsIn : Ports → List (interface.Port D))
    (t t' : table.Table Ports Routes) : Prop where
  ports_own : PortsSameOwn (portsIn t.ports) (portsIn t'.ports)
  routes : t'.routes = t.routes
  index : t'.index = t.index
  now : t'.now = t.now
  expiry : t'.expiry = t.expiry
  has_net : t'.has_net = t.has_net
  limit : t'.limit = t.limit
  identification : t'.identification = t.identification

theorem sendTableFrame_refl {Ports Routes D : Type} (portsIn : Ports → List (interface.Port D))
    (t : table.Table Ports Routes) : SendTableFrame portsIn t t :=
  ⟨portsRel_refl (fun _ => ⟨rfl, rfl⟩) _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sendTableFrame_trans {Ports Routes D : Type} {portsIn : Ports → List (interface.Port D)}
    {t0 t1 t2 : table.Table Ports Routes} (h1 : SendTableFrame portsIn t0 t1) (h2 : SendTableFrame portsIn t1 t2) :
    SendTableFrame portsIn t0 t2 :=
  ⟨portsRel_trans (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.trans a.2⟩) h1.ports_own h2.ports_own,
   h2.routes.trans h1.routes, h2.index.trans h1.index, h2.now.trans h1.now, h2.expiry.trans h1.expiry,
   h2.has_net.trans h1.has_net, h2.limit.trans h1.limit, h2.identification.trans h1.identification⟩

structure SendViewFrame {R : Type} (v v' : View R) : Prop where
  ports : v'.ports = v.ports
  routes : v'.routes = v.routes
  now : v'.now = v.now
  rule : v'.rule = v.rule
  told : v'.told = v.told
  numbered : v'.numbered = v.numbered
  written : v'.written = v.written
  coming : v'.coming = v.coming

theorem sendViewFrame_refl {R : Type} (v : View R) : SendViewFrame v v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sendViewFrame_trans {R : Type} {v0 v1 v2 : View R} (h1 : SendViewFrame v0 v1) (h2 : SendViewFrame v1 v2) :
    SendViewFrame v0 v2 :=
  ⟨h2.ports.trans h1.ports, h2.routes.trans h1.routes, h2.now.trans h1.now, h2.rule.trans h1.rule,
   h2.told.trans h1.told, h2.numbered.trans h1.numbered, h2.written.trans h1.written, h2.coming.trans h1.coming⟩

structure SendQueueFrame {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (at_ : Nat) (q q' : queue.Queue Slots) : Prop where
  slots_len : (slotsIn q'.slots).length = (slotsIn q.slots).length
  at_hand : q'.at_hand = q.at_hand
  next_eq : ∀ i (h1 : i < (slotsIn q'.slots).length) (h0 : i < (slotsIn q.slots).length),
    ((slotsIn q'.slots)[i]'h1).next = ((slotsIn q.slots)[i]'h0).next
  meta_ne : ∀ i (h1 : i < (slotsIn q'.slots).length) (h0 : i < (slotsIn q.slots).length),
    i ≠ at_ → SlotMetaEq ((slotsIn q.slots)[i]'h0) ((slotsIn q'.slots)[i]'h1)

theorem sendQueueFrame_refl {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (at_ : Nat) (q : queue.Queue Slots) : SendQueueFrame slotsIn at_ q q :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => slotMetaEq_refl _⟩

theorem sendQueueFrame_trans {Slots : Type} {MTU : Usize} {slotsIn : Slots → List (memory.Slot MTU)}
    {at_ : Nat} {q0 q1 q2 : queue.Queue Slots} (h1 : SendQueueFrame slotsIn at_ q0 q1)
    (h2 : SendQueueFrame slotsIn at_ q1 q2) : SendQueueFrame slotsIn at_ q0 q2 :=
  ⟨h2.slots_len.trans h1.slots_len, h2.at_hand.trans h1.at_hand,
   fun i h2' h0 => (h2.next_eq i h2' (h1.slots_len.symm ▸ h0)).trans (h1.next_eq i (h1.slots_len.symm ▸ h0) h0),
   fun i h2' h0 hne => slotMetaEq_trans (h1.meta_ne i (h1.slots_len.symm ▸ h0) h0 hne)
     (h2.meta_ne i h2' (h1.slots_len.symm ▸ h0) hne)⟩

theorem sendQueueFrame_set_held {Slots : Type} {MTU : Usize} {slotsIn : Slots → List (memory.Slot MTU)}
    {q q' : queue.Queue Slots} {at_ : Usize} (hat : at_.val < (slotsIn q.slots).length) {h' : memory.Held}
    (hslots : slotsIn q'.slots = (slotsIn q.slots).set at_.val { (slotsIn q.slots)[at_.val]'hat with held := h' })
    (hah : q'.at_hand = q.at_hand) : SendQueueFrame slotsIn at_.val q q' := by
  refine ⟨by rw [hslots, List.length_set], hah, fun i _ h0 => ?_,
    fun i _ _ hne => by simp only [hslots, List.getElem_set_ne (Ne.symm hne)]; exact slotMetaEq_refl _⟩
  by_cases heq : at_.val = i
  · subst heq; simp only [hslots, List.getElem_set_self (by simpa [List.length_set] using h0)]
  · simp only [hslots, List.getElem_set_ne heq]

structure SendRouterFrame {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D)) (slotsIn : Slots → List (memory.Slot MTU))
    (s s' : router.Router Ports Routes Slots R) : Prop where
  table : SendTableFrame portsIn s.table s'.table
  rule : s'.rule = s.rule
  is_lent : s'.is_lent = s.is_lent
  read_by_net : s'.read_by_net = s.read_by_net
  at_hand : s'.queue.at_hand = s.queue.at_hand
  slots_len : (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length
  at_hand_slot : ∀ (h1 : s'.queue.at_hand.val < (slotsIn s'.queue.slots).length)
      (h0 : s.queue.at_hand.val < (slotsIn s.queue.slots).length),
    SlotMetaEq ((slotsIn s.queue.slots)[s.queue.at_hand.val]'h0) ((slotsIn s'.queue.slots)[s'.queue.at_hand.val]'h1)

theorem sendRouterFrame_refl {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D)) (slotsIn : Slots → List (memory.Slot MTU))
    (s : router.Router Ports Routes Slots R) : SendRouterFrame portsIn slotsIn s s :=
  ⟨sendTableFrame_refl portsIn s.table, rfl, rfl, rfl, rfl, rfl, fun _ _ => slotMetaEq_refl _⟩

theorem sendRouterFrame_trans {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port D)} {slotsIn : Slots → List (memory.Slot MTU)}
    {s0 s1 s2 : router.Router Ports Routes Slots R}
    (h1 : SendRouterFrame portsIn slotsIn s0 s1) (h2 : SendRouterFrame portsIn slotsIn s1 s2) :
    SendRouterFrame portsIn slotsIn s0 s2 :=
  ⟨sendTableFrame_trans h1.table h2.table, h2.rule.trans h1.rule, h2.is_lent.trans h1.is_lent,
   h2.read_by_net.trans h1.read_by_net, h2.at_hand.trans h1.at_hand, h2.slots_len.trans h1.slots_len,
   fun h2' h0 => slotMetaEq_trans (h1.at_hand_slot (by rw [h1.at_hand, h1.slots_len]; exact h0) h0)
     (h2.at_hand_slot h2' (by rw [h1.at_hand, h1.slots_len]; exact h0))⟩

theorem sendRouterFrame_of_drop {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port D)} {slotsIn : Slots → List (memory.Slot MTU)}
    {s s' : router.Router Ports Routes Slots R} (hf : RouterDropFrame portsIn slotsIn s s') :
    SendRouterFrame portsIn slotsIn s s' :=
  ⟨⟨portsSameOwn_of_onlyMeta hf.ports_meta, hf.routes, hf.index, hf.now, hf.expiry, hf.has_net, hf.limit, hf.identification⟩,
   hf.rule, hf.is_lent, hf.read_by_net, hf.at_hand, hf.slots_len, hf.at_hand_slot⟩

private def endTag : table.End → Nat
  | .Forwarded => 0 | .Malformed => 1 | .Unrouted => 2 | .Expired => 3
  | .TooBig => 4 | .NoAnswer => 5 | .Full => 6 | .Refused => 7
  | .NoPort => 8 | .Changed => 9

private theorem endTag_inj {a b : table.End} (h : endTag a = endTag b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : DecidableEq table.End := fun a b =>
  if h : endTag a = endTag b then isTrue (endTag_inj h) else isFalse (fun heq => h (congrArg endTag heq))

instance : DecidableEq router.Sent
  | .Ended a, .Ended b =>
    match decEq a b with
    | isTrue h => isTrue (congrArg router.Sent.Ended h)
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | .Waits, .Waits => isTrue rfl
  | .Ask, .Ask => isTrue rfl
  | .Blocked, .Blocked => isTrue rfl
  | .Ended _, .Waits => isFalse (fun h => by cases h)
  | .Ended _, .Ask => isFalse (fun h => by cases h)
  | .Ended _, .Blocked => isFalse (fun h => by cases h)
  | .Waits, .Ended _ => isFalse (fun h => by cases h)
  | .Waits, .Ask => isFalse (fun h => by cases h)
  | .Waits, .Blocked => isFalse (fun h => by cases h)
  | .Ask, .Ended _ => isFalse (fun h => by cases h)
  | .Ask, .Waits => isFalse (fun h => by cases h)
  | .Ask, .Blocked => isFalse (fun h => by cases h)
  | .Blocked, .Ended _ => isFalse (fun h => by cases h)
  | .Blocked, .Waits => isFalse (fun h => by cases h)
  | .Blocked, .Ask => isFalse (fun h => by cases h)

/-- Postcondition bundle for `send_from_loop_core`, parameterized by a queue invariant `Q`
and arbitrary surrounding held lists `heldBefore`/`heldAfter`. -/
def SendFromCorePost {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D))) (slotsIn : Slots → List (memory.Slot MTU))
    (rule : rules.Rule R) (LinkInv : List (interface.Port (Recorded D)) → View R → Prop)
    (Q : queue.Queue Slots → Prop)
    (t t' : table.Table Ports Routes) (q q' : queue.Queue Slots)
    (at_ port : Usize) (b allowFresh : Bool) (next_hop : fictionet_core.addresses.Address) (sent : Usize)
    (res : router.Sent) (v : View R) (hat : at_.val < (slotsIn q.slots).length)
    (heldBefore heldAfter : List Kept) (S : Prop) : Prop :=
  ∃ (sentOut : List Sent) (v' : View R),
    SendTableFrame portsIn t t' ∧ SendRecordDelta (portsIn t.ports) (portsIn t'.ports) sentOut ∧
    (res = .Blocked → refusalsAt (portsIn t.ports) port.val < refusalsAt (portsIn t'.ports) port.val) ∧
    SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧ LinkInv (portsIn t'.ports) v' ∧
    SendQueueFrame slotsIn at_.val q q' ∧ Q q' ∧
    ∃ h1 : at_.val < (slotsIn q'.slots).length,
      let sl := (slotsIn q.slots)[at_.val]'hat
      let sl' := (slotsIn q'.slots)[at_.val]'h1
      sl'.len = sl.len ∧ sl'.is_silent = sl.is_silent ∧
      v'.held = (if res = .Ended .Forwarded then heldBefore ++ heldAfter else heldBefore ++ slotKept sl' S :: heldAfter) ∧
      SlotSendReady v' sl' ∧ sl'.held.hop = .Port port next_hop ∧
      (∀ hop, HopBackedAt (portsIn t.ports) port hop → HopBackedAt (portsIn t'.ports) port hop) ∧
      (b = true ∨ allowFresh = true ∨ sent ≠ 0#usize → res ≠ .Ask) ∧
      (b = true → res = .Waits → HopBackedAt (portsIn t'.ports) port next_hop) ∧
      (b = false → res = .Waits → sl'.held.is_asked = true → HopBackedAt (portsIn t'.ports) port next_hop) ∧
      (res = .Ask → sl'.held = sl.held)

/-- Postcondition bundle for `send_from_loop`, including `HopBacked` preservation
on `port` and `HopBackedAt` on `next_hop` when an asked packet continues waiting. -/
def SendFromLoopPost {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D))) (slotsIn : Slots → List (memory.Slot MTU))
    (rule : rules.Rule R) (LinkInv : List (interface.Port (Recorded D)) → View R → Prop)
    (t t' : table.Table Ports Routes) (q q' : queue.Queue Slots)
    (at_ port : Usize) (b allowFresh : Bool) (next_hop : fictionet_core.addresses.Address)
    (res : router.Sent) (v : View R)
    (read : Option Usize) (pre suf free : List Nat) (silents : Nat → Prop) (extra : List Kept) : Prop :=
  ∃ (sentOut : List Sent) (v' : View R),
    SendTableFrame portsIn t t' ∧ SendRecordDelta (portsIn t.ports) (portsIn t'.ports) sentOut ∧
    (res = .Blocked → refusalsAt (portsIn t.ports) port.val < refusalsAt (portsIn t'.ports) port.val) ∧
    SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧ LinkInv (portsIn t'.ports) v' ∧
    SendQueueFrame slotsIn at_.val q q' ∧
    QueueViewRel slotsIn q' read (pre ++ at_.val :: suf) free silents
      (heldOfChain (slotsIn q'.slots) silents (pre ++ at_.val :: suf)) ∧
    v'.held = (if res = .Ended .Forwarded then heldOfChain (slotsIn q'.slots) silents (pre ++ suf)
      else heldOfChain (slotsIn q'.slots) silents (pre ++ at_.val :: suf)) ++ extra ∧
    (∀ h1 : at_.val < (slotsIn q'.slots).length, SlotSendReady v' ((slotsIn q'.slots)[at_.val]'h1)) ∧
    (∀ h1 : at_.val < (slotsIn q'.slots).length, ((slotsIn q'.slots)[at_.val]'h1).held.hop = .Port port next_hop) ∧
    (∀ hop, HopBackedAt (portsIn t.ports) port hop → HopBackedAt (portsIn t'.ports) port hop) ∧
    (b = true ∨ allowFresh = true → res ≠ .Ask) ∧
    (b = true → res = .Waits → HopBackedAt (portsIn t'.ports) port next_hop) ∧
    (∀ h1 : at_.val < (slotsIn q'.slots).length, b = false → res = .Waits →
      ((slotsIn q'.slots)[at_.val]'h1).held.is_asked = true →
      HopBackedAt (portsIn t'.ports) port next_hop)

/-- Postcondition bundle for `send_waiting_for_loop` and `send_waiting_for`. -/
def SendWaitingForPost {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D))) (slotsIn : Slots → List (memory.Slot MTU))
    (rule : rules.Rule R) (LinkInv : List (interface.Port (Recorded D)) → View R → Prop)
    (port : Usize) (asked bOut : Bool)
    (s after : router.Router Ports Routes Slots R) (v : View R) (silents : Nat → Prop)
    (extra : List Kept) : Prop :=
  ∃ (sentOut : List Sent) (v' : View R) (waiting' free' : List Nat) (held_q' : List Kept),
    SendRouterFrame portsIn slotsIn s after ∧
    SendRecordDelta (portsIn s.table.ports) (portsIn after.table.ports) sentOut ∧
    SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧
    LinkInv (portsIn after.table.ports) v' ∧
    QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held_q' ∧
    v'.held = held_q' ++ extra ∧
    AllSlotsReady v' (slotsIn after.queue.slots) waiting' ∧
    (asked = true → bOut = true → AskedSlotsBacked (portsIn after.table.ports) (slotsIn after.queue.slots) waiting' port)

theorem octetsOf_inj {a b : fictionet_core.addresses.Address} (h : octetsOf a = octetsOf b) : a = b := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y => exact congrArg fictionet_core.addresses.Address.V4 (Std.Array.ext x y h)
    | V6 y =>
      have hlen := congrArg List.length h
      change x.val.length = y.val.length at hlen
      rw [x.property, y.property] at hlen; cases hlen
  | V6 x =>
    cases b with
    | V4 y =>
      have hlen := congrArg List.length h
      change x.val.length = y.val.length at hlen
      rw [x.property, y.property] at hlen; cases hlen
    | V6 y => exact congrArg fictionet_core.addresses.Address.V6 (Std.Array.ext x y h)

theorem hopBackedAt_of_askedSlotsBacked {D R : Type} {MTU : Usize}
    {ps : List (interface.Port (Recorded D))} {slots : List (memory.Slot MTU)}
    {waiting : List Nat} {silents : Nat → Prop} {extra : List Kept} {v : View R} {port : Usize}
    (hheld : v.held = heldOfChain slots silents waiting ++ extra)
    (hwlt : ∀ i ∈ waiting, i < slots.length)
    (hbacked : AskedSlotsBacked ps slots waiting port)
    (hextra : ∀ x ∈ extra, ∀ a, ¬ x.Asked a)
    (next_hop : fictionet_core.addresses.Address) :
    HopBackedAt ps port next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop) := by
  by_cases h : ∃ x ∈ v.held, x.Asked (port.val, octetsOf next_hop)
  · left
    obtain ⟨x, hx, hxa⟩ := h
    rw [hheld, List.mem_append] at hx
    rcases hx with hq | he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hilt := hwlt i hi
      rw [slotAtKept_of_lt hilt] at hxa
      obtain ⟨_, _, hop, _, hst, hnb⟩ := hxa
      dsimp only [slotKept] at hst
      obtain ⟨_, _, rfl, _, hask⟩ := Stage.waits.inj hst
      cases hhop : (slots[i]'hilt).held.hop with
      | Host => rw [hhop] at hnb; simp [neighbor] at hnb
      | Port p ip =>
        rw [hhop] at hnb; simp only [neighbor, List.mem_singleton] at hnb
        have hp : p = port := UScalar.eq_of_val_eq (congrArg Prod.fst hnb).symm
        have hip : ip = next_hop := octetsOf_inj (congrArg Prod.snd hnb).symm
        subst hp hip
        exact hbacked i hi hilt hask ip hhop
    · exact absurd hxa (hextra x he _)
  · right; intro x hx; exact fun hxa => h ⟨x, hx, hxa⟩

/-- Postcondition bundle for `send_waiting_loop` and `send_waiting`. -/
def SendWaitingPost {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D))) (slotsIn : Slots → List (memory.Slot MTU))
    (rule : rules.Rule R) (LinkInv : List (interface.Port (Recorded D)) → View R → Prop)
    (s after : router.Router Ports Routes Slots R) (v : View R) (silents : Nat → Prop)
    (extra : List Kept) : Prop :=
  ∃ (sentOut : List Sent) (v' : View R) (waiting' free' : List Nat) (held_q' : List Kept),
    SendRouterFrame portsIn slotsIn s after ∧
    SendRecordDelta (portsIn s.table.ports) (portsIn after.table.ports) sentOut ∧
    SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧
    LinkInv (portsIn after.table.ports) v' ∧
    QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held_q' ∧
    v'.held = held_q' ++ extra ∧
    AllSlotsReady v' (slotsIn after.queue.slots) waiting'

/-- `Router.drop_for` preserving `SlotMetaEq` on every surviving slot. -/
theorem drop_for_meta {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn) (rule : rules.Rule R)
    (s s' : router.Router Ports Routes Slots R) (place : queue.Place) (end_ : table.End)
    {pre suf free : List Nat} {a : Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents held)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place)) {next' : Option queue.Place}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', s')) :
    RouterDropFrame portsIn slotsIn s s' ∧
    (∀ i (h1 : i < (slotsIn s'.queue.slots).length) (h0 : i < (slotsIn s.queue.slots).length),
      i ≠ place.at.val → SlotMetaEq ((slotsIn s.queue.slots)[i]'h0) ((slotsIn s'.queue.slots)[i]'h1)) ∧
    held = heldOfChain (slotsIn s.queue.slots) silents pre ++
      slotAtKept (slotsIn s.queue.slots) silents a :: heldOfChain (slotsIn s.queue.slots) silents suf ∧
    QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
      (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
    WalkCursor (slotsIn s'.queue.slots) pre suf next' := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨_, _, _, hrem, hgb, hlen2, hah2, hmeta, hsplit, hr2, hw2⟩ :=
    queueViewRel_remove_give_back hSlots s.queue s.read_by_net hr hw
  unfold router.Router.drop_for at hrun; rw [hslot, bind_ok] at hrun
  let Goal := RouterDropFrame portsIn slotsIn s s' ∧
    (∀ i (h1 : i < (slotsIn s'.queue.slots).length) (h0 : i < (slotsIn s.queue.slots).length),
      i ≠ place.at.val → SlotMetaEq ((slotsIn s.queue.slots)[i]'h0) ((slotsIn s'.queue.slots)[i]'h1)) ∧
    held = heldOfChain (slotsIn s.queue.slots) silents pre ++
      slotAtKept (slotsIn s.queue.slots) silents place.at.val :: heldOfChain (slotsIn s.queue.slots) silents suf ∧
    QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
      (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
    WalkCursor (slotsIn s'.queue.slots) pre suf next'
  have htail : ∀ t0, Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t0.ports) →
      t0.routes = s.table.routes → t0.index = s.table.index → t0.now = s.table.now → t0.expiry = s.table.expiry →
      t0.has_net = s.table.has_net → t0.limit = s.table.limit → t0.identification = s.table.identification →
      router.Router.drop_packet portRoom routeRoom slotRoom rule (recording driver)
        { s with table := t0 } place = ok (next', s') → Goal := by
    intro t0 hpm0 hrt0 hidx0 hnow0 hexp0 hnet0 hlim0 hid0 hdp
    obtain ⟨_, hgoes, hpm1, hrt1, hnow1, hexp1, hnet1, hlim1, hid1⟩ :=
      Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
        (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩) (fun ps p => interface_at_mut_frame ps p)
    have hidx1 := Effect.Router.table_one_goes_index hgoes
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
      portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place hslot hgoes hrem hgb))
    exact ⟨⟨portsOnlyMeta_trans hpm0 hpm1, hrt1.trans hrt0, hidx1.trans hidx0, hnow1.trans hnow0, hexp1.trans hexp0,
        hnet1.trans hnet0, hlim1.trans hlim0, hid1.trans hid0, rfl, rfl, rfl, hah2, hlen2,
        fun h1 h0 => by
          simpa only [hah2] using hmeta s.queue.at_hand.val (by simpa only [hah2] using h1) h0
            (fun eq => hr.valid.at_hand_not_wait (by simp [eq]))⟩, hmeta, hsplit, hr2, hw2⟩
  cases hmade : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with
  | true =>
    simp only [hmade, ↓reduceIte, bind_ok] at hrun
    exact htail s.table (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl rfl rfl hrun
  | false =>
    simp only [hmade, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨t0, hcnt, hpm0, hrt0, hnow0, hexp0, hnet0, _, hlim0, hid0⟩ :=
      Table.count_frame hPorts routeRoom s.table ((slotsIn s.queue.slots)[place.at.val]'hat).origin end_
        (fun ps p => interface_at_mut_frame ps p)
    rw [hcnt, bind_ok] at hrun; exact htail t0 hpm0 hrt0 (Effect.Router.table_count_index hcnt) hnow0 hexp0 hnet0 hlim0 hid0 hrun

end RouterProofs.Contained.Top

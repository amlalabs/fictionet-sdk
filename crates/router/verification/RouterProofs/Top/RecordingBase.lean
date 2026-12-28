import RouterAcceptance.Native
import CoreProofs.Lemmas.CountedBound
import Library

/-! # Base definitions for device recording, device independence, and log extension

Establishes `working_recording`, the `DevSame` combinators for device-independent
counted calls, and the `RecExtends` / `PortExtends` / `PortsExtends` relations
with `exists_passed_of_portsExtends` and `RecordingTableContract`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Top.Recording

/-! ## 1. `Working` is preserved by `RouterAccept.recording` -/

theorem working_recording {D : Type} {driver : fictionet_stack.device.Device D}
    (hw : RouterAccept.Working driver) :
    RouterAccept.Working (RouterAccept.recording driver) where
  capabilities r := hw.capabilities r.device
  receive r now := by
    unfold RouterAccept.recording
    obtain ⟨⟨frame, dev'⟩, h⟩ := hw.receive r.device now
    exact ⟨_, by dsimp only; rw [h, Std.bind_ok]; rfl⟩
  release r := by
    unfold RouterAccept.recording
    obtain ⟨dev', h⟩ := hw.release r.device
    exact ⟨_, by dsimp only; rw [h, Std.bind_ok]⟩
  transmit r now len := by
    unfold RouterAccept.recording
    obtain ⟨⟨lent, back⟩, h⟩ := hw.transmit r.device now len
    exact ⟨_, by dsimp only; rw [h, Std.bind_ok]; rfl⟩
  send r := by
    unfold RouterAccept.recording
    obtain ⟨dev', h⟩ := hw.send r.device
    exact ⟨_, by dsimp only; rw [h, Std.bind_ok]⟩

/-! ## 2. Device independence (`RouterAccept.Alone`) for every non-poll public call -/

section DevSameTools

unseal Counted.C
attribute [local implicit_reducible] Counted.C

theorem run_bind_of {α : Type _} {β : Type _} {m : Counted.C α} {k : α → Counted.C β}
    {a : α} {b : β} {c1 c2 : Nat}
    (hm : m.run = ok (a, c1)) (hk : (k a).run = ok (b, c2)) :
    (Counted.C.bind m k).run = ok (b, c1 + c2) := by
  simp only [Counted.C.run, Counted.C.bind] at hm hk ⊢
  rw [hm, Std.bind_ok, hk, Std.bind_ok]

/-- A counted computation whose successful `(answer, steps)` is independent of the device driver. -/
def DevSame {D : Type} {α : Type _} (m : fictionet_stack.device.Device D → Counted.C α) : Prop :=
  ∀ (d1 d2 : fictionet_stack.device.Device D) (r : α) (c : Nat),
    (m d1).run = ok (r, c) → (m d2).run = ok (r, c)

theorem DevSame.const {D : Type} {α : Type _} (t : Counted.C α) :
    DevSame (D := D) (fun _ => t) :=
  fun _ _ _ _ h => h

theorem DevSame.of_eq {D : Type} {α : Type _}
    {m : fictionet_stack.device.Device D → Counted.C α}
    (h : ∀ d1 d2, m d1 = m d2) : DevSame m :=
  fun d1 d2 _ _ hr => h d1 d2 ▸ hr

theorem DevSame.bind {D : Type} {α : Type _} {β : Type _}
    {m : fictionet_stack.device.Device D → Counted.C α}
    {k : fictionet_stack.device.Device D → α → Counted.C β}
    (hm : DevSame m) (hk : ∀ a, DevSame (fun d => k d a)) :
    DevSame (fun d => Counted.C.bind (m d) (k d)) := by
  intro d1 d2 r c h
  obtain ⟨a, c1, c2, h1, h2, rfl⟩ := Counted.run_bind_inv_explicit h
  exact run_bind_of (hm d1 d2 a c1 h1) (hk a d1 d2 r c2 h2)

theorem DevSame.ite {D : Type} {α : Type _} {p : Prop} [Decidable p]
    {t f : fictionet_stack.device.Device D → Counted.C α}
    (ht : p → DevSame t) (hf : ¬p → DevSame f) :
    DevSame (fun d => if p then t d else f d) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

theorem DevSame.alone {D : Type} {α : Type}
    {m : fictionet_stack.device.Device (RouterAccept.Recorded D) → Counted.C α}
    (hs : DevSame m) (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    {ans : α} {steps : Nat} (h : (m d0).run = ok (ans, steps)) :
    RouterAccept.Alone m ans steps :=
  fun any => hs d0 any ans steps h


end DevSameTools

/-! ## 3. Monotonicity of `RouterAccept.recording` across `Counted.router.Router.poll` -/

/-- A recorded device's `came` and `went` logs only grow by appending. -/
def RecExtends {D : Type} (r1 r2 : RouterAccept.Recorded D) : Prop :=
  (∃ c, r2.came = r1.came ++ c) ∧ (∃ w, r2.went = r1.went ++ w)

theorem RecExtends.refl {D : Type} (r : RouterAccept.Recorded D) : RecExtends r r :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem RecExtends.trans {D : Type} {r1 r2 r3 : RouterAccept.Recorded D}
    (h1 : RecExtends r1 r2) (h2 : RecExtends r2 r3) : RecExtends r1 r3 := by
  obtain ⟨⟨c1, hc1⟩, ⟨w1, hw1⟩⟩ := h1
  obtain ⟨⟨c2, hc2⟩, ⟨w2, hw2⟩⟩ := h2
  exact ⟨⟨c1 ++ c2, by rw [hc2, hc1, List.append_assoc]⟩,
    ⟨w1 ++ w2, by rw [hw2, hw1, List.append_assoc]⟩⟩

/-- Each port keeps its `none`/`some` slot shape and only appends to its recorded logs. -/
def PortExtends {D : Type} (p1 p2 : interface.Port (RouterAccept.Recorded D)) : Prop :=
  match p1.used, p2.used with
  | none, none => True
  | some u1, some u2 => RecExtends u1.device u2.device
  | _, _ => False

theorem PortExtends.refl {D : Type} (p : interface.Port (RouterAccept.Recorded D)) :
    PortExtends p p := by
  unfold PortExtends
  cases p.used with
  | none => trivial
  | some u => exact RecExtends.refl u.device

theorem PortExtends.trans {D : Type} {p1 p2 p3 : interface.Port (RouterAccept.Recorded D)}
    (h1 : PortExtends p1 p2) (h2 : PortExtends p2 p3) : PortExtends p1 p3 := by
  unfold PortExtends at h1 h2 ⊢
  cases h1u : p1.used <;> cases h2u : p2.used <;> cases h3u : p3.used <;>
    simp_all only
  exact RecExtends.trans h1 h2

/-- Pointwise `PortExtends` on port lists of the same length. -/
structure PortsExtends {D : Type} (ps1 ps2 : List (interface.Port (RouterAccept.Recorded D))) : Prop where
  length_eq : ps1.length = ps2.length
  at_ : ∀ i, (hi : i < ps1.length) → PortExtends ps1[i] (ps2[i]'(length_eq ▸ hi))

theorem PortsExtends.refl {D : Type} (ps : List (interface.Port (RouterAccept.Recorded D))) :
    PortsExtends ps ps :=
  ⟨rfl, fun i hi => PortExtends.refl ps[i]⟩

theorem PortsExtends.trans {D : Type} {ps1 ps2 ps3 : List (interface.Port (RouterAccept.Recorded D))}
    (h1 : PortsExtends ps1 ps2) (h2 : PortsExtends ps2 ps3) : PortsExtends ps1 ps3 :=
  ⟨h1.1.trans h2.1, fun i hi => (h1.2 i hi).trans (h2.2 i (h1.1 ▸ hi))⟩

/-- `PortsExtends` directly produces the `came`/`went` witness functions of `DoesSo.poll`. -/
theorem exists_passed_of_portsExtends {D : Type}
    {ps1 ps2 : List (interface.Port (RouterAccept.Recorded D))}
    (h : PortsExtends ps1 ps2) :
    ∃ came went : Nat → List RouterAccept.Octets,
      ∀ p, RouterAccept.recordAt ps2 p =
        ((RouterAccept.recordAt ps1 p).1 ++ came p, (RouterAccept.recordAt ps1 p).2 ++ went p) := by
  have hpt : ∀ p, ∃ cw : List RouterAccept.Octets × List RouterAccept.Octets,
      RouterAccept.recordAt ps2 p =
        ((RouterAccept.recordAt ps1 p).1 ++ cw.1, (RouterAccept.recordAt ps1 p).2 ++ cw.2) := by
    intro p
    by_cases hlt : p < ps1.length
    · have hlt2 : p < ps2.length := h.1 ▸ hlt
      have hpe := h.2 p hlt
      unfold RouterAccept.recordAt
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
      unfold PortExtends at hpe
      rcases h1 : ps1[p] with ⟨o1⟩
      rcases h2 : ps2[p] with ⟨o2⟩
      rw [h1, h2] at hpe
      dsimp only at hpe
      cases o1 with
      | none =>
        cases o2 with
        | none => exact ⟨([], []), rfl⟩
        | some u2 => exact hpe.elim
      | some u1 =>
        cases o2 with
        | none => exact hpe.elim
        | some u2 =>
          obtain ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ := hpe
          exact ⟨(c, w), by dsimp only; rw [hc, hw]⟩
    · have hge1 : ps1.length ≤ p := Nat.le_of_not_lt hlt
      have hge2 : ps2.length ≤ p := h.1 ▸ hge1
      unfold RouterAccept.recordAt
      rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
      exact ⟨([], []), rfl⟩
  exact ⟨fun p => (Classical.choose (hpt p)).1, fun p => (Classical.choose (hpt p)).2,
    fun p => Classical.choose_spec (hpt p)⟩

theorem recording_receive_extends {D : Type} {driver : fictionet_stack.device.Device D}
    {r r' : RouterAccept.Recorded D} {now : RouterAccept.Instant} {frame : Option (Slice U8)}
    (h : (RouterAccept.recording driver).receive r now = ok (frame, r')) :
    RecExtends r r' := by
  unfold RouterAccept.recording at h
  dsimp only at h
  obtain ⟨⟨f, d'⟩, _, heq⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj heq)
  exact ⟨⟨f.toList.map (·.val), rfl⟩, ⟨[], by simp⟩⟩

theorem recording_release_extends {D : Type} {driver : fictionet_stack.device.Device D}
    {r r' : RouterAccept.Recorded D}
    (h : (RouterAccept.recording driver).release r = ok r') :
    RecExtends r r' := by
  unfold RouterAccept.recording at h
  dsimp only at h
  obtain ⟨d', _, heq⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj heq
  exact RecExtends.refl r

theorem recording_transmit_extends {D : Type} {driver : fictionet_stack.device.Device D}
    {r : RouterAccept.Recorded D} {now : RouterAccept.Instant} {len : Usize}
    {lent : Option (Slice U8)} {back : Option (Slice U8) → RouterAccept.Recorded D}
    (h : (RouterAccept.recording driver).transmit r now len = ok (lent, back)) :
    ∀ filled, RecExtends r (back filled) := by
  unfold RouterAccept.recording at h
  dsimp only at h
  obtain ⟨⟨l, b⟩, _, heq⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj heq)
  intro filled
  exact RecExtends.refl r

theorem recording_send_extends {D : Type} {driver : fictionet_stack.device.Device D}
    {r r' : RouterAccept.Recorded D}
    (h : (RouterAccept.recording driver).send r = ok r') :
    RecExtends r r' := by
  unfold RouterAccept.recording at h
  dsimp only at h
  obtain ⟨d', _, heq⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj heq
  exact ⟨⟨[], by simp⟩, ⟨[r.filled], rfl⟩⟩

/-- Frame facts needed from `Table` and `Interface` to show `Router::poll` preserves `PortsExtends`.
Each field is a direct consequence of the owning `Effect/Table/*` or `Effect/Interface/*` lemma. -/
structure RecordingTableContract {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D))) : Prop where
  port_mut_none : ∀ (t : table.Table Ports Routes) (port : Usize) back,
    table.Table.port_mut portRoom routeRoom t port = ok (none, back) →
    PortsExtends (portsIn t.ports) (portsIn (back none).ports)
  port_mut_some : ∀ (t : table.Table Ports Routes) (port : Usize) u back,
    table.Table.port_mut portRoom routeRoom t port = ok (some u, back) →
    ∀ u', RecExtends u.device u'.device →
      PortsExtends (portsIn t.ports) (portsIn (back (some u')).ports)
  advance : ∀ (t : table.Table Ports Routes) now b t',
    table.Table.advance portRoom routeRoom t now = ok (b, t') →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  find_expiry : ∀ (t : table.Table Ports Routes) t',
    table.Table.find_expiry portRoom routeRoom t = ok t' →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  count : ∀ (t : table.Table Ports Routes) orig e t',
    table.Table.count portRoom routeRoom t orig e = ok t' →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  one_waits : ∀ (t : table.Table Ports Routes) orig t',
    table.Table.one_waits portRoom routeRoom t orig = ok t' →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  one_goes : ∀ (t : table.Table Ports Routes) orig t',
    table.Table.one_goes portRoom routeRoom t orig = ok t' →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  report : ∀ (t : table.Table Ports Routes) orig seen rep mtu out o t' out',
    table.Table.report portRoom routeRoom t orig seen rep mtu out = ok (o, t', out') →
    PortsExtends (portsIn t.ports) (portsIn t'.ports)
  unanswered : ∀ (u : interface.Used (RouterAccept.Recorded D)) ms o u',
    interface.Used.unanswered u ms = ok (o, u') →
    RecExtends u.device u'.device


end RouterProofs.Top.Recording

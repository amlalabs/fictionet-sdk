import StackProofs.Lemmas.SliceWalk
import StackProofs.Top.Accept.TcpFits
import StackProofs.Top.Accept.UdpFits

/-! # `socket_layout`: how many sockets a set has, for every configuration

It always returns. It reads the groups of TCP and then those of UDP, each from the first on. `Ok` has the number of
sockets of each kind, as a natural number, with no bound on the groups. `InvalidConfig` says that there is no place for a
reset or that a layer refuses a group's buffers, and `Overflow` that a number does not fit a `usize`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open SliceWalk (at_end at_next)

set_option autoImplicit false

namespace StackTop.SocketLayout

/-- What a checked sum answers: the sum, or `none` past `usize`. -/
def SumIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a + b
  | some s => s.val = a + b

/-- What a checked product answers: the product, or `none` past `usize`. -/
def ProdIs (a b : Nat) : Option Usize → Prop
  | none => Usize.max < a * b
  | some s => s.val = a * b

theorem max_val : (core.num.Usize.MAX).val = Usize.max := by
  simp [core.num.Usize.MAX]

theorem add_spec (a b : Usize) :
    ∃ r, sockets.layout.add a b = ok r ∧ SumIs a.val b.val r := by
  unfold sockets.layout.add
  have hm := max_val
  have hb : b.val ≤ (core.num.Usize.MAX).val := by rw [hm]; scalar_tac
  obtain ⟨i, hi, hiv, -⟩ := Library.ok_of_spec (Usize.sub_spec hb)
  rw [hi, bind_ok]
  split
  · next h =>
    refine ⟨none, rfl, ?_⟩
    simp only [SumIs]
    have : i.val < a.val := h
    omega
  · next h =>
    have hle : a.val + b.val ≤ Usize.max := by
      have : a.val ≤ i.val := Nat.le_of_not_lt h
      omega
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.add_spec hle)
    rw [hs, bind_ok]
    exact ⟨some s, rfl, hsv⟩

theorem mul_spec (a b : Usize) :
    ∃ r, sockets.layout.mul a b = ok r ∧ ProdIs a.val b.val r := by
  unfold sockets.layout.mul
  have hm := max_val
  split
  · next hne =>
    have ha : a.val ≠ 0 := by
      intro h0; apply absurd hne; simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      exact UScalar.eq_of_val_eq (by simpa using h0)
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.div_spec core.num.Usize.MAX ha)
    rw [hm] at hiv
    rw [hi, bind_ok]
    split
    · next h =>
      refine ⟨none, rfl, ?_⟩
      simp only [ProdIs]
      have hlt : Usize.max / a.val < b.val := by have : i.val < b.val := h; omega
      have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ha)).mp hlt
      rw [Nat.mul_comm] at this
      exact this
    · next h =>
      have hle : a.val * b.val ≤ Usize.max := by
        have hb : b.val ≤ Usize.max / a.val := by
          have : b.val ≤ i.val := Nat.le_of_not_lt h
          omega
        exact (Nat.mul_le_mul_left a.val hb).trans (Nat.mul_div_le Usize.max a.val)
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.mul_spec hle)
      rw [hs, bind_ok]
      exact ⟨some s, rfl, hsv⟩
  · next hz =>
    have ha : a.val = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
      simpa using congrArg UScalar.val (by simpa using hz : a = 0#usize)
    have hle : a.val * b.val ≤ Usize.max := by rw [ha]; simp
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.mul_spec hle)
    rw [hs, bind_ok]
    exact ⟨some s, rfl, hsv⟩

/-- How many sockets `groups` has. -/
def countOf {B : Type} (groups : List (Usize × B)) : Nat := (groups.map (·.1.val)).sum

/-- What a sum over `groups` answers, from `total` on, when the layer takes the buffers of which `Takes` holds. -/
def Counted {B : Type} (Takes : B → Prop) (total : Nat) (groups : List (Usize × B)) :
    core.result.Result Usize sockets.layout.LayoutError → Prop
  | .Ok count => (∀ group ∈ groups, Takes group.2) ∧ count.val = total + countOf groups
  | .Err .InvalidConfig => ∃ group ∈ groups, ¬ Takes group.2
  | .Err .Overflow => Usize.max < total + countOf groups

/-- The loop of `tcp_sockets` and that of `udp_sockets`, which differ in how they ask whether buffers are taken. -/
private theorem groups_counted {B : Type} {fits : B → Result Bool} {Takes : B → Prop}
    (asks : ∀ buffers, ∃ taken, fits buffers = ok taken ∧ (taken = true ↔ Takes buffers)) {groups : Slice (Usize × B)}
    {loop : Usize → Usize → Result (core.result.Result Usize sockets.layout.LayoutError)}
    (turn : ∀ total i, loop total i =
      if i < Slice.len groups then do
        let group ← Slice.index_usize groups i
        let taken ← fits group.2
        if taken then do
          let sum ← sockets.layout.add total group.1
          match sum with
          | none => ok (core.result.Result.Err sockets.layout.LayoutError.Overflow)
          | some sum => do
            let next ← i + 1#usize
            loop sum next
        else ok (core.result.Result.Err sockets.layout.LayoutError.InvalidConfig)
      else ok (core.result.Result.Ok total)) {rest : List (Usize × B)} :
    ∀ {total i}, groups.val.drop i.val = rest → ∃ answer, loop total i = ok answer ∧ Counted Takes total.val rest answer := by
  induction rest with
  | nil => exact fun left => ⟨_, (turn _ _).trans (ite_eq_right (at_end left)), nofun, rfl⟩
  | cons group rest ih =>
    intro total i left
    obtain ⟨more, read, next, step, left⟩ := at_next left
    obtain ⟨taken, asked, takes⟩ := asks group.2
    obtain ⟨sum, added, sumIs⟩ := add_spec total group.1
    simp only [turn total i, ite_eq_left more, read, asked, added, step, bind_ok]
    cases taken with
    | false => exact ⟨_, rfl, group, List.mem_cons_self, fun is => nomatch takes.mpr is⟩
    | true =>
      simp only [↓reduceIte]
      have count : countOf (group :: rest) = group.1.val + countOf rest := List.sum_cons
      cases sum with
      | none => exact ⟨_, rfl, by simp only [Counted, SumIs] at sumIs ⊢; omega⟩
      | some sum =>
        obtain ⟨answer, run, counted⟩ := ih (total := sum) left
        refine ⟨answer, run, ?_⟩
        rw [show sum.val = total.val + group.1.val from sumIs] at counted
        rcases answer with _ | _ | _
        · exact ⟨List.forall_mem_cons.mpr ⟨takes.mp rfl, counted.1⟩, by rw [counted.2, count, Nat.add_assoc]⟩
        · exact counted.imp fun _ => .imp_left (List.mem_cons_of_mem _)
        · simp only [Counted] at counted ⊢; omega

/-- The limits the layers take. -/
def Valid (cfg : sockets.layout.SocketConfig) : Prop :=
  cfg.resets.val ≠ 0 ∧ (∀ group ∈ cfg.tcp.val, ¬ StackAccept.TcpMisfit group.2) ∧
    ∀ group ∈ cfg.udp.val, StackAccept.UdpBuffersFit group.2

/-- Each number of sockets fits a `usize`. -/
def Fits (cfg : sockets.layout.SocketConfig) : Prop :=
  countOf cfg.tcp.val ≤ Usize.max ∧ countOf cfg.udp.val ≤ Usize.max

/-- What `socket_layout` answers. -/
def Answer (cfg : sockets.layout.SocketConfig) :
    core.result.Result sockets.layout.SocketLayout sockets.layout.LayoutError → Prop
  | .Ok l => Valid cfg ∧ l.tcp.val = countOf cfg.tcp.val ∧ l.udp.val = countOf cfg.udp.val
  | .Err .InvalidConfig => ¬ Valid cfg
  | .Err .Overflow => ¬ Fits cfg

/-- **`socket_layout` is exact, for every configuration.** It returns; `Ok` has the exact numbers, for limits that the
layers take, and each refusal says what is so. -/
theorem socket_layout_spec (cfg : sockets.layout.SocketConfig) :
    ∃ r, sockets.layout.socket_layout cfg = ok r ∧ Answer cfg r := by
  unfold sockets.layout.socket_layout
  by_cases none_ : cfg.resets = 0#usize
  · exact ⟨_, ite_eq_left none_, fun valid => valid.1 (congrArg UScalar.val none_)⟩
  rw [ite_eq_right none_]
  have places : cfg.resets.val ≠ 0 := fun zero => none_ (UScalar.eq_of_val_eq zero)
  obtain ⟨tcp, tcpRun, tcpIs⟩ := groups_counted StackAccept.tcp_fits_spec (groups := cfg.tcp)
    (loop := sockets.layout.tcp_sockets_loop cfg.tcp)
    (fun _ _ => by rw [sockets.layout.tcp_sockets_loop]; rfl) (total := 0#usize) (i := 0#usize) rfl
  obtain ⟨udp, udpRun, udpIs⟩ := groups_counted StackAccept.udp_fits_spec (groups := cfg.udp)
    (loop := sockets.layout.udp_sockets_loop cfg.udp)
    (fun _ _ => by rw [sockets.layout.udp_sockets_loop]; simp only [sockets.layout.queue_sizes, bind_ok]; rfl)
    (total := 0#usize) (i := 0#usize) rfl
  simp only [Counted, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at tcpIs udpIs
  simp only [sockets.layout.tcp_sockets, sockets.layout.udp_sockets, tcpRun, udpRun, bind_ok]
  rcases tcp with count | _ | _
  · rcases udp with count' | _ | _
    · exact ⟨_, rfl, ⟨places, tcpIs.1, udpIs.1⟩, tcpIs.2, udpIs.2⟩
    · exact ⟨_, rfl, fun valid => let ⟨_, member, not⟩ := udpIs; not (valid.2.2 _ member)⟩
    · exact ⟨_, rfl, fun fits => Nat.not_le.mpr udpIs fits.2⟩
  · exact ⟨_, rfl, fun valid => let ⟨_, member, not⟩ := tcpIs; not (valid.2.1 _ member)⟩
  · exact ⟨_, rfl, fun fits => Nat.not_le.mpr tcpIs fits.1⟩

end StackTop.SocketLayout

#print axioms StackTop.SocketLayout.socket_layout_spec

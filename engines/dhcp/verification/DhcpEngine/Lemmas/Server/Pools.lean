import DhcpEngine.Inv.Server
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Server.Config.OwnAddress
import DhcpEngine.Effect.Server.Config.PoolOf
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.Sound

/-! # The server's pools and the lists its tables are

Facts every method of the server reads its state through:

* results, arenas (`lawful_view`), addresses (`ip_inj`, `ip_and`);
* first indices of a list (`FirstFrom`) as `find?`, and `find?` after
  `set` (`find?_set`);
* the pools of a sound configuration (`config::sound`) have subnet numbers
  under their masks and pairwise distinct, so a pool row is named by its
  subnet number (`network_inj`); `pool_of` is `poolAt`, `own_address` is
  `selfOf`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv

namespace DhcpServerTable
/-! ## Results -/

theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

theorem usize_succ (i : Usize) (h : i.val < Usize.max) :
    ∃ z : Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

theorem index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem len_val {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by
  simp [Slice.len]

/-! ## Arenas -/

theorem viewOf_ok {X T : Type} {r : core.convert.AsRef X (Slice T)} {x : X} {s : Slice T}
    (h : core.convert.AsRef.as_ref r x = ok s) : viewOf r x = s.val := by
  simp [viewOf, h]

/-- What a lawful arena reads and writes back: `as_ref` and `as_mut` show
the slice the view is, and a slice of that length written back is the new
view. -/
theorem lawful_view {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (hl : Machines.Storage.SliceLawful r m) (x : X) :
    ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧ core.convert.AsMut.as_mut m x = ok (s, back) ∧
      viewOf r x = s.val ∧ ∀ s' : Slice T, s'.val.length = s.val.length → viewOf r (back s') = s'.val := by
  obtain ⟨s, back, h1, ⟨h2, h3⟩⟩ := hl x
  exact ⟨s, back, h1, ⟨h2, viewOf_ok h1, fun s' hs' => viewOf_ok (h3 s' hs')⟩⟩

/-! ## Addresses and octets -/

theorem ip_toNat (x : U32) : (ip x).toNat = x.val := DhcpEngineValues.u32_ofNat_toNat x

theorem ip_inj {x y : U32} : ip x = ip y ↔ x = y := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    rw [← ip_toNat x, ← ip_toNat y, h]
  · intro h; rw [h]

theorem ip_and (x y : U32) : ip (x &&& y) = ip x &&& ip y := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [ip, UInt32.toBitVec_and, DhcpEngineValues.u32_ofNat_toBitVec, UScalar.bv_and]

theorem ip_zero : ip 0#u32 = 0 := rfl

theorem ip_eq_zero {x : U32} : ip x = 0 ↔ x = 0#u32 := by
  rw [← ip_zero, ip_inj]

theorem oct_inj {x y : U8} : oct x = oct y ↔ x = y := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have hb : x.bv = y.bv := congrArg UInt8.toBitVec h
    show x.bv.toNat = y.bv.toNat
    rw [hb]
  · intro h; rw [h]

theorem octs_inj {l l' : List U8} : octs l = octs l' ↔ l = l' :=
  List.map_inj_right (fun _ _ h => oct_inj.mp h)

/-! ## First rows -/

/-- `o` is the first index from `i` below `n` of an element of `l` that
meets `P`; `none` when no such element. -/
def FirstFrom {α : Type} (l : List α) (n i : Nat) (P : α → Prop) : Option Usize → Prop
  | none => ∀ j (h : j < l.length), i ≤ j → j < n → ¬ P l[j]
  | some p => i ≤ p.val ∧ p.val < n ∧ ∃ h : p.val < l.length, P l[p.val] ∧
      ∀ j (h : j < l.length), i ≤ j → j < p.val → ¬ P l[j]

theorem FirstFrom.stop {α : Type} {l : List α} {n i : Nat} {P : α → Prop} (h : n ≤ i) :
    FirstFrom l n i P none := fun _ _ hj hjn => absurd (Nat.lt_of_lt_of_le hjn h) (by omega)

theorem FirstFrom.here {α : Type} {l : List α} {n : Nat} {P : α → Prop} {i : Usize}
    (hn : i.val < n) (hl : i.val < l.length) (hp : P l[i.val]) : FirstFrom l n i.val P (some i) :=
  ⟨Nat.le_refl _, hn, hl, ⟨hp, fun _ _ h1 h2 => absurd h1 (by omega)⟩⟩

theorem FirstFrom.next {α : Type} {l : List α} {n i : Nat} {P : α → Prop} {o : Option Usize}
    (hnp : ∀ h : i < l.length, ¬ P l[i]) (hf : FirstFrom l n (i + 1) P o) : FirstFrom l n i P o := by
  cases o with
  | none =>
    intro j hj hij hjn
    by_cases he : j = i
    · subst he; exact hnp hj
    · exact hf j hj (by omega) hjn
  | some p =>
    obtain ⟨h1, h2, h3, ⟨h4, h5⟩⟩ := hf
    refine ⟨by omega, h2, h3, ⟨h4, fun j hj hij hjp => ?_⟩⟩
    by_cases he : j = i
    · subst he; exact hnp hj
    · exact h5 j hj (by omega) hjp

/-- A first-row search of the first `n` rows, as `FirstFrom`. -/
theorem firstFrom_of_firstAt {α : Type} {l : List α} {n : Nat} {P : α → Prop} [DecidablePred P]
    {p : α → Bool} (hp : ∀ x, p x = decide (P x)) {o : Option Usize} (hn : n ≤ l.length)
    (h : DhcpServerEffect.FirstAt (l.take n) p 0 o) : FirstFrom l n 0 P o := by
  cases o with
  | none =>
    intro j hj _ hjn
    have := h.take_none hn j hjn (Nat.zero_le _)
    rw [hp] at this
    simpa using this
  | some k =>
    obtain ⟨hk, -, hit, miss⟩ := h.take_some hn
    refine ⟨Nat.zero_le _, hk, by omega, ?_, fun j hj _ hjk => ?_⟩
    · rw [hp] at hit
      simpa using hit
    · have := miss j hjk (Nat.zero_le _)
      rw [hp] at this
      simpa using this

/-- `find?` after `set`: the new element is found at `j` when `j` is the
first index whose element meets `p`, else `find?` is as before. -/
theorem find?_set {α : Type} {l : List α} {p : α → Bool} {j : Nat} {v : α} (hj : j < l.length)
    (hv : p v = p l[j]) :
    (l.set j v).find? p =
      if p l[j] = true ∧ ∀ x ∈ l.take j, p x = false then some v else l.find? p := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hv
      by_cases ha : p a = true
      · simp [ha, hv]
      · simp [ha, hv]
    | succ j =>
      have hj' : j < t.length := by simpa using hj
      simp only [List.getElem_cons_succ] at hv
      simp only [List.set_cons_succ, List.find?_cons, List.getElem_cons_succ, List.take_succ_cons,
        List.mem_cons, forall_eq_or_imp]
      rw [ih hj' hv]
      by_cases ha : p a = true
      · simp [ha]
      · simp [ha]

/-- The element at the first index meeting `p` is what `find?` finds. -/
theorem find?_first {α : Type} {l : List α} {p : α → Bool} {j : Nat} (hj : j < l.length)
    (hp : p l[j] = true) (hb : ∀ x ∈ l.take j, p x = false) : l.find? p = some l[j] := by
  have h := find?_set (v := l[j]) (p := p) hj rfl
  rw [List.set_getElem_self] at h
  rw [h, ite_eq_left ⟨hp, hb⟩]

theorem find?_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons, h a (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

/-- A first index from 0, as `find?` over the first `n` elements. -/
theorem find?_of_firstFrom {α : Type} {l : List α} {n : Nat} {P : α → Prop} [DecidablePred P]
    {o : Option Usize} (hf : FirstFrom l n 0 P o) (hn : n ≤ l.length) :
    (l.take n).find? (fun a => decide (P a)) = o.bind (fun p => l[p.val]?) := by
  cases o with
  | none =>
    simp only [Option.bind_none, List.find?_eq_none, decide_eq_true_eq]
    intro x hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at hjx
    rw [← hjx]
    simp only [List.length_take] at hj
    exact hf j (by omega) (Nat.zero_le _) (by omega)
  | some p =>
    obtain ⟨-, hpn, hpl, ⟨hp, hb⟩⟩ := hf
    have hpt : p.val < (l.take n).length := by simp; omega
    have h := find?_first (p := fun a => decide (P a)) hpt (by simpa using hp) (by
      intro x hx
      rw [List.take_take] at hx
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take] at hjx
      simp only [List.length_take] at hj
      rw [← hjx]
      simpa using hb j (by omega) (Nat.zero_le _) (by omega))
    rw [h]
    simp [List.getElem?_eq_getElem hpl]

/-- No element before a first index meets `P`. -/
theorem FirstFrom.before {α : Type} {l : List α} {n : Nat} {P : α → Prop} {p : Usize}
    (hf : FirstFrom l n 0 (P) (some p)) : ∀ x ∈ l.take p.val, ¬ P x := by
  obtain ⟨-, -, hpl, ⟨-, hb⟩⟩ := hf
  intro x hx
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_take] at hjx
  simp only [List.length_take] at hj
  rw [← hjx]
  exact hb j (by omega) (Nat.zero_le _) (by omega)

/-! ## The configuration's pools -/

theorem sound_pools {c : server.config.Config} (h : server.config.sound c = ok true) :
    ∀ j (hj : j < c.pools.val.length),
      server.config.pool_sound c.pools.val[j] = ok true ∧
      ∀ j' (hj' : j' < c.pools.val.length), j < j' →
        server.config.overlap c.pools.val[j] c.pools.val[j'] = ok false := by
  intro j hj
  obtain ⟨h1, h2⟩ := DhcpServerEffect.pools_sound_rows ((DhcpServerEffect.sound_true c).1 h).pools j hj
  exact ⟨h1, fun j' hj' hjj' => h2 j' hj' hjj'⟩

/-- A sound pool's subnet number is under its mask. -/
theorem pool_sound_network {p : server.config.Pool} (h : server.config.pool_sound p = ok true) :
    (p.network &&& p.mask) = p.network :=
  ((DhcpServerEffect.pool_sound_true p).1 h).network

/-- The subnet numbers of a sound configuration's pools are under their
masks. -/
theorem network_masked {c : server.config.Config} (h : server.config.sound c = ok true) (j : Nat)
    (hj : j < c.pools.val.length) :
    (c.pools.val[j].network &&& c.pools.val[j].mask) = c.pools.val[j].network :=
  pool_sound_network (sound_pools h j hj).1

/-- A sound configuration's pools have distinct subnet numbers. -/
theorem network_inj {c : server.config.Config} (h : server.config.sound c = ok true) {i j : Nat}
    (hi : i < c.pools.val.length) (hj : j < c.pools.val.length)
    (he : c.pools.val[i].network = c.pools.val[j].network) : i = j := by
  have key : ∀ a b (ha : a < c.pools.val.length) (hb : b < c.pools.val.length), a < b →
      c.pools.val[a].network ≠ c.pools.val[b].network := by
    intro a b ha hb hab hne
    have ho := DhcpServerEffect.overlap_false ((sound_pools h a ha).2 b hb hab)
    have hm := network_masked h b hb
    exact ho.1 (by rw [hne]; exact hm)
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd he (key i j hi hj hij)
  · exact hij
  · exact absurd he.symm (key j i hj hi hij)

/-- `pool_of` is `poolAt`: the first pool whose subnet holds the address. -/
theorem pool_of_spec (pools : Slice server.config.Pool) (x : U32) :
    ∃ o, server.config.pool_of pools x = ok o ∧
      match o with
      | none => poolAt pools.val (ip x) = none
      | some p => ∃ h : p.val < pools.val.length, poolAt pools.val (ip x) = some pools.val[p.val] := by
  obtain ⟨o, ho, hf⟩ := DhcpServerEffect.pool_of_ok pools x
  refine ⟨o, ho, ?_⟩
  have hpoolAt : poolAt pools.val (ip x) = pools.val.find? (DhcpServerEffect.onPool x) := by
    unfold poolAt
    apply find?_congr_mem
    intro p _
    rw [← ip_and, Bool.eq_iff_iff, beq_iff_eq, DhcpServerEffect.onPool, decide_eq_true_eq, ip_inj]
  rw [hpoolAt, ← hf.find]
  cases o with
  | none => rfl
  | some p => exact ⟨hf.lt, by simp [List.getElem?_eq_getElem hf.lt]⟩

/-- `subnetOf` of an address a pool row holds is that row's subnet number. -/
theorem subnetOf_of_poolAt {pools : List server.config.Pool} {a : Dhcp.IPv4}
    {p : server.config.Pool} (h : poolAt pools a = some p) : subnetOf pools a = ip p.network := by
  simp [subnetOf, h]

theorem subnetOf_of_poolAt_none {pools : List server.config.Pool} {a : Dhcp.IPv4}
    (h : poolAt pools a = none) : subnetOf pools a = a := by
  simp [subnetOf, h]

/-- No pool of a sound configuration has a subnet number `poolAt` misses. -/
theorem network_off_pools {c : server.config.Config} (h : server.config.sound c = ok true)
    {a : Dhcp.IPv4} (hn : poolAt c.pools.val a = none) (j : Nat) (hj : j < c.pools.val.length) :
    ip c.pools.val[j].network ≠ a := by
  intro he
  unfold poolAt at hn
  rw [List.find?_eq_none] at hn
  apply hn c.pools.val[j] (List.getElem_mem hj)
  rw [← he, ← ip_and, network_masked h j hj]
  simp

/-- `own_address` is `selfOf`. -/
theorem own_address_spec (pools : Slice server.config.Pool) (x : U32) :
    server.config.own_address pools x = ok (decide (∃ p ∈ pools.val, p.server_address = x)) :=
  DhcpServerEffect.own_address_eq pools x

theorem own_address_self (c : server.config.Config) (x : U32) :
    server.config.own_address c.pools x =
      ok (decide (∃ p ∈ c.pools.val, ip p.server_address = ip x)) := by
  rw [own_address_spec]
  simp only [ip_inj]

end DhcpServerTable

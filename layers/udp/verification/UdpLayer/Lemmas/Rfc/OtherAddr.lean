import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Lemmas.Rfc.Verdict

/-! # The host's other addresses

`Udp.addresses` holds every address of the host a datagram may go from
besides the interface's (`source4`, `source6`); `0` marks an empty place
(RFC 1122 3.3.4.2). `held4` and `held6` find a nonzero address among them.
UDP checks a queued datagram's source against them when it is queued and when
the host's addresses change (`check`), and keeps the answer in the entry
(`Entry::Outbound`'s `source`). `sendable_spec`, `boots_spec`,
`find_acquiring_spec` and `refuse_spec` state the send checks that read that
answer; `Dropped` is the send queues across the drops. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem held4_loop_spec (xs : Std.Array U32 4#usize) (a : U32) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ b, held4_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u32 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hlen : xs.val.length = 4 := xs.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held4_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt' : at'.val < xs.length := by simp [hlen]; scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Std.Array.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u32) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

theorem held6_loop_spec (xs : Std.Array U128 4#usize) (a : U128) :
    ∀ (k : Nat) (at' : Usize), 4 - at'.val = k →
      ∃ b, held6_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u128 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hlen : xs.val.length = 4 := xs.property
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held6_loop]
      have : ¬ at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < memory.ADDRESSES := by simp only [memory.ADDRESSES]; scalar_tac
    have hlt' : at'.val < xs.length := by simp [hlen]; scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Std.Array.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u128) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

/-- `held4` finds `a` among the host's IPv4 addresses, `0` never. -/
theorem held4_spec (xs : Std.Array U32 4#usize) (a : U32) :
    ∃ b, held4 xs a = ok b ∧ (b = true ↔ a ≠ 0#u32 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held4_loop_spec xs a 4 0#usize rfl
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- The same for IPv6. -/
theorem held6_spec (xs : Std.Array U128 4#usize) (a : U128) :
    ∃ b, held6 xs a = ok b ∧ (b = true ↔ a ≠ 0#u128 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held6_loop_spec xs a 4 0#usize rfl
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- A datagram from `l` to `r` goes from one of `ad`'s addresses, of the
remote's family, never `0`. -/
def OtherAddr (ad : memory.Addresses) :
    fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 u, .V4 _ => core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ ad.v4.val
  | .V6 u, .V6 _ =>
      core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ ad.v6.val
  | _, _ => False

/-- Whether a queued entry's source was checked to be one of the host's
addresses (`Entry::Outbound`'s `source`). -/
def checkedOf : Entry → Bool
  | .Outbound _ .Held _ _ _ => true
  | _ => false

/-- The Source Port a queued entry was queued from. -/
def portOfEntry : Entry → U16
  | .Outbound sp _ _ _ _ => sp
  | .Datagram _ _ _ => 0#u16

/-- `sendable`: the source checked when the datagram was queued, or
`source_ok`, and the datagram fits. -/
theorem sendable_eq {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) :
    Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ self m =
      if checkedOf m.entry then fits_family m.remote m.len self.size4_max self.size6_max
      else (do
        let b ← source_ok m.local m.remote self.source4 self.source6
        if b then fits_family m.remote m.len self.size4_max self.size6_max else ok false) := by
  unfold Udp.sendable
  rcases m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, b', k⟩
  · cases sc <;> simp [checkedOf]
  · simp [checkedOf]

/-- What `sendable` answers: the source was checked when the datagram was
queued (`checkedOf`) or `source_ok` accepts it, and the datagram fits
(`fits_family`). -/
theorem sendable_iff {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) (b : Bool)
    (h : Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ self m = ok b) :
    b = true ↔ ((checkedOf m.entry = true ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
      fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  rw [sendable_eq] at h
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
  rw [hf] at h ⊢
  rw [hc]
  cases hck : checkedOf m.entry
  · rw [hc] at h
    cases c
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
  · simp only [hck, ↓reduceIte, Result.ok.injEq] at h
    subst h; simp

/-- `sendable` always answers. -/
theorem sendable_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) :
    ∃ b, Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ self m = ok b ∧
      (b = true ↔ ((checkedOf m.entry = true ∨
          source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true)) := by
  have hex : ∃ b, Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ self m = ok b := by
    obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
    obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
    rw [sendable_eq, hf, hc]
    cases checkedOf m.entry <;> cases c <;> simp
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, sendable_iff refM mutM refP mutP rowsI refA BOOT self m b hb⟩

/-- A socket among the first `n` rows of `t`, bound to `port` (not zero),
holds the bootstrap permission. -/
def AcqRow {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (n : Usize)
    (port : U16) : Prop :=
  ∃ j s, j.val < n.val ∧ rowsI.row t j = ok (some s) ∧ s.port = port ∧ port ≠ 0#u16 ∧
    s.bootstrap = .Acquiring

theorem find_acquiring_loop_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (refA : core.convert.AsRef A memory.Addresses) (BOOT : Result Bootstrap)
    (t : R) (port : U16) (count : Usize) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_acquiring_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ :
          memory.Memory X M P R A) t port count at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.find_acquiring_loop]
      have : ¬ at' < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro j hj hj' s _ _
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < count := by scalar_tac
    obtain ⟨o, ho⟩ := hrow at'
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
      have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, hr, hm⟩ := ih at1 (by omega)
    have hnext : ∀ (hn : ∀ s, rowsI.row t at' = ok (some s) →
        ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring)),
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) →
              ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
      intro hn
      rcases r with _ | j
      · intro j hj hj' s hs
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact hn s hs
        · exact hm j (by omega) hj' s hs
      · obtain ⟨h1, h2, h3⟩ := hm
        exact ⟨by omega, h2, h3⟩
    rcases o with _ | s
    · refine ⟨r, ?_, hnext (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.find_acquiring_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hr]
    · by_cases hT : s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
      · refine ⟨some at', ?_, le_refl _, hlt, s, ho, hT⟩
        rw [Udp.find_acquiring_loop]
        obtain ⟨h1, h2, h3⟩ := hT
        simp [hlt, ho, h1, h2, h3]
      · refine ⟨r, ?_, hnext (fun s' hs' => by rw [ho] at hs'; simp at hs'; subst hs'; exact hT)⟩
        rw [Udp.find_acquiring_loop]
        have hcond : ¬ (((s.port = port) && (port != 0#u16)) &&
            (match s.bootstrap with | .Off => false | .Acquiring => true)) = true := by
          intro hc
          apply hT
          cases hb : s.bootstrap <;> simp_all
        cases hb : s.bootstrap <;> simp_all

/-- What `find_acquiring` answers once the memory's bound has a value: a
socket bound to `port` holding the permission, in a memory whose sockets may
hold it, or none. -/
theorem find_acquiring_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (refA : core.convert.AsRef A memory.Addresses) (b : Bootstrap)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (port : U16) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ r, Udp.find_acquiring (⟨ok b, refM, mutM, refP, mutP, rowsI, refA⟩ :
        memory.Memory X M P R A) self port = ok r ∧
      (r.isSome = true ↔ acquiringOf b = true ∧ AcqRow rowsI self.rows n port) ∧
      ∀ j, r = some j → j.val < n.val ∧ ∃ s, rowsI.row self.rows j = ok (some s) ∧
        s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring := by
  have acquiring := bootstrap_acquiring_spec b refM mutM refP mutP rowsI refA self.bootstrap hmode
  cases b
  · refine ⟨none, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf], by simp [acquiringOf],
      fun j h => by cases h⟩
  · obtain ⟨r, hr, hm⟩ := find_acquiring_loop_spec (X := X) refM mutM refP mutP rowsI refA
      (ok .Acquiring) self.rows port n hrow n.val 0#usize (by simp)
    refine ⟨r, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf, hn, hr], ?_, ?_⟩
    · rcases r with _ | j
      · simp only [Option.isSome_none, Bool.false_eq_true, acquiringOf, true_and, false_iff]
        rintro ⟨j, s, hj, hs, hT⟩
        exact hm j (by simp) hj s hs hT
      · simp only [Option.isSome_some, acquiringOf, true_and, true_iff]
        obtain ⟨-, hj, s, hs, hT⟩ := hm
        exact ⟨j, s, hj, hs, hT⟩
    · intro j hj
      subst hj
      obtain ⟨-, hj, s, hs, hT⟩ := hm
      exact ⟨hj, s, hs, hT⟩

/-- A datagram queued from 0.0.0.0 under the permission goes from there now:
to 255.255.255.255, and the socket bound to the port it was queued from holds
the permission. -/
def BootsNow {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (n : Usize)
    (m : Meta) : Prop :=
  bootSendOf .Acquiring m.local m.remote = true ∧ AcqRow rowsI t n (portOfEntry m.entry)

/-- What `boots` answers once the memory's bound has a value. -/
theorem boots_spec {X M P R A : Type} (b : Bootstrap) (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ c, Udp.boots ⟨ok b, refM, mutM, refP, mutP, rowsI, refA⟩ self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow rowsI self.rows n m) := by
  obtain ⟨r, hr, hiff, -⟩ := find_acquiring_spec refM mutM refP mutP rowsI refA b self hmode
    (portOfEntry m.entry) n hn hrow
  unfold Udp.boots
  rw [unspecified_source_spec b refM mutM refP mutP rowsI refA m self.bootstrap hmode]
  cases hu : (unspecOf m.entry && acquiringOf b)
  · exact ⟨false, by simp, by simp⟩
  · have hacq : acquiringOf b = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
    cases hbs : bootSendOf .Acquiring m.local m.remote
    · refine ⟨false, ?_, by simp [BootsNow, hbs]⟩
      rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, bb, k⟩ <;> simp [bootstrap_send_eq, hbs]
    · refine ⟨r.isSome, ?_, ?_⟩
      · rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, bb, k⟩ <;>
          (rw [hm] at hr; simp only [portOfEntry] at hr; simp [bootstrap_send_eq, hbs, hr])
      · rw [hiff]; simp [BootsNow, hbs, hacq]

/-- What `sendable_unspecified` answers once the memory's bound has a value. -/
theorem sendable_unspecified_spec {X M P R A : Type} (b : Bootstrap) (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ c, Udp.sendable_unspecified ⟨ok b, refM, mutM, refP, mutP, rowsI, refA⟩ self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow rowsI self.rows n m ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  unfold Udp.sendable_unspecified
  obtain ⟨c, hc, hcv⟩ := boots_spec b refM mutM refP mutP rowsI refA self hmode m n hn hrow
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  rw [hc]
  cases c
  · exact ⟨false, by simp, by simp only [Bool.false_eq_true, false_iff]; intro h; exact absurd (hcv.2 ⟨h.1, h.2.1⟩) (by simp)⟩
  · refine ⟨f, by simp [hf], ?_⟩
    rw [hf]
    constructor
    · intro h; subst h; exact ⟨(hcv.1 rfl).1, (hcv.1 rfl).2, rfl⟩
    · rintro ⟨-, -, h⟩; simpa using h

theorem refuse_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (at' : Usize) (s : Socket M P) (back : Option (Socket M P) → R)
    (hrm : rowsI.row_mut self.rows at' = ok (some s, back)) (q' : Queue M P)
    (hpop : Queue.pop refM mutM refP mutP s.tx = ok q') :
    Udp.refuse ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ self at' =
      ok { self with rows := back (some { s with tx := q' }) } := by
  unfold Udp.refuse
  simp [hrm, hpop]

/-- `s1` is socket `s0` with some of the first datagrams of its send queue
dropped, each one that `unsendable` holds of. -/
def Dropped {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (unsendable : Meta → Prop)
    (s0 s1 : Socket M P) : Prop :=
  s1.port = s0.port ∧ s1.address = s0.address ∧ s1.rx = s0.rx ∧ s1.tx.meta = s0.tx.meta ∧
  s1.tx.payload = s0.tx.payload ∧ s1.tx.len.val ≤ s0.tx.len.val ∧
  ∀ met, refM.as_ref s0.tx.meta = ok met →
    (s1.tx.len.val ≠ 0 →
      s1.tx.start.val = (s0.tx.start.val + (s0.tx.len.val - s1.tx.len.val)) % met.length) ∧
    ∀ k, k < s0.tx.len.val - s1.tx.len.val → ∀ m ∈ met.val[(s0.tx.start.val + k) % met.length]?,
      unsendable m

theorem dropped_refl {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (hP : ∀ x : P, ∃ s, refP.as_ref x = ok s)
    (u : Meta → Prop) (s : Socket M P) (hinv : TxInv refM refP s.tx) : Dropped refM u s s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun met hm => ⟨fun h => ?_, fun k hk => by omega⟩⟩
  obtain ⟨pay, hp⟩ := hP s.tx.payload
  obtain ⟨-, hst, -⟩ := hinv met pay hm hp
  rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (hst h)]

theorem dropped_trans {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (u : Meta → Prop) (s0 s1 : Socket M P) (q' : Queue M P)
    (hm' : q'.meta = s0.tx.meta) (hp' : q'.payload = s0.tx.payload)
    (hl : q'.len.val + 1 = s0.tx.len.val)
    (hst : q'.len.val ≠ 0 → ∀ met, refM.as_ref s0.tx.meta = ok met →
      q'.start.val = (s0.tx.start.val + 1) % met.length)
    (hfront : ∀ met, refM.as_ref s0.tx.meta = ok met → ∀ m ∈ met.val[s0.tx.start.val % met.length]?, u m)
    (h : Dropped refM u { s0 with tx := q' } s1) : Dropped refM u s0 s1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, by rw [h4, hm'], by rw [h5, hp'], by omega, fun met hm => ?_⟩
  have hm2 : refM.as_ref ({ s0 with tx := q' } : Socket M P).tx.meta = ok met := by
    simp only; rw [hm']; exact hm
  obtain ⟨hs, hk⟩ := h7 met hm2
  simp only at hs hk
  refine ⟨fun hne => ?_, fun k hk' m hmm => ?_⟩
  · have hq : q'.len.val ≠ 0 := by omega
    rw [hs hne, hst hq met hm, Nat.mod_add_mod]
    congr 1
    omega
  · rcases k with _ | k
    · exact hfront met hm m (by simpa using hmm)
    · have hq : q'.len.val ≠ 0 := by omega
      apply hk k (by omega) m
      rw [hst hq met hm, Nat.mod_add_mod]
      rw [show s0.tx.start.val + 1 + k = s0.tx.start.val + (k + 1) by omega]
      exact hmm

end UdpLayerRfc

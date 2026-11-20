import IpReassembly6

/-!
# What every held reassembly keeps

The facts `Kept.zeroStored`, `Kept.ecn`, `Kept.zero4`, `Kept.zero6`, `Kept.ends`,
`Kept.fragmentEnd` and `Good.zeroHeaders` (`IpGood.lean`) state about each
reassembly slot, proved together: the IPv6 finish rebuilds the
packet from the stored header, so the walk of the rebuilt packet needs the
stored header's facts, and the slot that walk may start needs them again.

* The offset-zero fragment's stored header holds the fixed header of its
  family, and the Next Header octet named by `nextHeaderField` lies inside it
  (RFC 791 3.2 step 11; RFC 8200 4.5: "all headers up to, but not including,
  the Fragment header of the first fragment packet"). An IPv4 one is the
  datagram's own header, with its Protocol field (RFC 791 3.1).
* The quoted invoking packet holds the fixed header (RFC 1122 3.3.2; RFC 792,
  RFC 4443 3.3).
* An IPv4 stored header is exactly as long as its IHL says and its options
  pass the receive checks, and the quoted datagram fits its 16-bit Total
  Length (RFC 791 3.1, RFC 1122 3.2.1.8).
* An IPv6 stored header leaves a Payload Length of at most 65,535 after the
  fixed header: a first fragment is kept only when its reassembled packet
  can fit one (RFC 8200 4.5, `Queueable`).
* Every kept fragment's ECN is a two-bit field (RFC 3168 5).
* Every kept fragment ends within 65,535 octets (RFC 791 3.1 Total Length;
  RFC 8200 4.5), and at or before the known end of its datagram (RFC 791
  3.2, RFC 1122 3.3.2, RFC 8200 4.5).
-/

namespace IpSpec

open FictionetSpec.Ip (byteAt v4Ihl v4Protocol v4TotalLength)

/-- The facts about a stored offset-zero fragment under key `k`. -/
def ZeroOk (k : Key) (z : Zero) : Prop :=
  headerOf k ≤ z.header.length ∧ z.nextHeaderField < z.header.length ∧
  (∀ a b c d, k = .v4 a b c d → z.header = header4 z.invoking ∧
    z.header.length ≤ 60 ∧ z.nextHeaderField = 9 ∧ z.nextHeader = v4Protocol z.invoking) ∧
  headerOf k ≤ z.invoking.length ∧
  (∀ a b c d, k = .v4 a b c d → z.header.length = v4Ihl z.header * 4 ∧
    optionsFault4 z.header = none ∧ z.invoking.length ≤ 65535) ∧
  (∀ a b c, k = .v6 a b c → z.header.length ≤ 40 + 65535) ∧
  (∀ a b c, k = .v6 a b c → 6 ≤ z.nextHeaderField)

/-- The facts about one reassembly slot. -/
def SlotOk (e : Key × Reassembly) : Prop :=
  (∀ z, e.2.zero = some z → ZeroOk e.1 z) ∧ (∀ f ∈ e.2.fragments, f.ecn < 4) ∧
  (∀ f ∈ e.2.fragments, f.finish ≤ 65535) ∧
  (∀ n, e.2.last = some n → ∀ f ∈ e.2.fragments, f.finish ≤ n) ∧
  (∀ a b c, e.1 = .v6 a b c → e.2.fragments.Pairwise (fun x y => ¬ Overlap x y)) ∧
  (∀ n, e.2.last = some n → e.2.fragments ≠ [])

def SlotsOk (s : Machine) : Prop := ∀ e ∈ s.slots, SlotOk e

theorem slotsOk_of_slots {s s' : Machine} (h : s'.slots = s.slots) (ok : SlotsOk s) :
    SlotsOk s' := by
  intro e mem
  rw [h] at mem
  exact ok e mem

theorem slotsOk_put {s : Machine} (k : Key) (v : Option Reassembly) (ok : SlotsOk s)
    (new : ∀ r, v = some r → SlotOk (k, r)) : SlotsOk (s.put k v) := by
  rw [Machine.put_eq]
  intro e mem
  rcases List.mem_append.mp mem with old | added
  · exact ok e (List.mem_of_mem_filter old)
  · cases v with
    | none => cases added
    | some r =>
        have eq := List.mem_singleton.mp added
        subst e
        exact new r rfl

theorem slotsOk_put_none {s : Machine} (k : Key) (ok : SlotsOk s) : SlotsOk (s.put k none) :=
  slotsOk_put k none ok (fun _ eq => by cases eq)

theorem slotOk_abandon (k : Key) (r : Reassembly) : SlotOk (k, abandon r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z stored
    cases stored
  · intro f mem
    cases mem
  · intro f mem
    cases mem
  · intro n known
    cases known
  · intro a b c _
    exact List.Pairwise.nil
  · intro n known
    cases known

theorem accumulate_zero {now : Nat} {old : Option Reassembly} {g : Fragment}
    {z : Option Zero} {zz : Zero} (h : (accumulate now old g z).zero = some zz) :
    z = some zz ∨ ∃ r, old = some r ∧ r.zero = some zz := by
  cases old with
  | none => exact Or.inl h
  | some r =>
      cases z with
      | none => exact Or.inr ⟨r, rfl, h⟩
      | some first => exact Or.inl h

theorem lookup_slotOk {s : Machine} (ok : SlotsOk s) {k : Key} {r : Reassembly}
    (found : s.lookup k = some r) : SlotOk (k, r) := by
  obtain ⟨⟨k0, r0⟩, mem, key, value⟩ := lookup_mem found
  dsimp only at key value
  subst key value
  exact ok _ mem

theorem zeroOk_accumulate {s : Machine} (ok : SlotsOk s) (k : Key) (g : Fragment)
    (z : Option Zero) (zero : ∀ zz, z = some zz → ZeroOk k zz) :
    ∀ zz, (accumulate s.now (s.lookup k) g z).zero = some zz → ZeroOk k zz := by
  intro zz stored
  rcases accumulate_zero stored with fresh | ⟨r, found, held⟩
  · exact zero zz fresh
  · exact (lookup_slotOk ok found).1 zz held

/-- Every fragment held with the new one passes a test the new one passes. -/
theorem accumulate_fragments {s : Machine} (ok : SlotsOk s) (k : Key) (g : Fragment)
    (z : Option Zero) (P : Fragment → Prop) (old : ∀ e, SlotOk e → ∀ f ∈ e.2.fragments, P f)
    (new : P g) : ∀ f ∈ (accumulate s.now (s.lookup k) g z).fragments, P f := by
  intro f mem
  cases found : s.lookup k with
  | none =>
      simp only [found, accumulate, List.mem_singleton] at mem
      subst f
      exact new
  | some r =>
      simp only [found, accumulate, List.mem_append, List.mem_singleton] at mem
      rcases mem with held | added
      · exact old _ (lookup_slotOk ok found) f held
      · subst f
        exact new

/-- RFC 791 3.2 step (10) and RFC 8200 4.5: the end is that of the last
fragment, and a kept fragment agrees with the end already known
(`EndFits`), so every held fragment ends at or before it. -/
theorem accumulate_ends {s : Machine} (ok : SlotsOk s) (k : Key) (g : Fragment)
    (z : Option Zero) (ends : ∀ r, s.lookup k = some r → EndFits r.fragments r.last g) :
    ∀ n, (accumulate s.now (s.lookup k) g z).last = some n →
      ∀ f ∈ (accumulate s.now (s.lookup k) g z).fragments, f.finish ≤ n := by
  intro n known f mem
  cases found : s.lookup k with
  | none =>
      simp only [found, accumulate, List.mem_singleton] at known mem
      subst f
      unfold FinalEnd at known
      split at known
      · cases known
      · cases known
        exact Nat.le_refl _
  | some r =>
      simp only [found, accumulate, List.mem_append, List.mem_singleton] at known mem
      have fit := ends r found
      unfold FinalEnd at known
      split at known
      · rcases mem with held | added
        · exact (lookup_slotOk ok found).2.2.2.1 n known f held
        · subst f
          exact (fit.1 n known).1
      · rename_i last
        cases known
        rcases mem with held | added
        · exact fit.2 (by simpa using last) f held
        · subst f
          exact Nat.le_refl _

theorem slotOk_accumulate {s : Machine} (ok : SlotsOk s) (k : Key) (g : Fragment)
    (z : Option Zero) (ecn : g.ecn < 4) (zero : ∀ zz, z = some zz → ZeroOk k zz)
    (finish : g.finish ≤ 65535)
    (ends : ∀ r, s.lookup k = some r → EndFits r.fragments r.last g)
    (apart : ∀ a b c, k = .v6 a b c → ∀ r, s.lookup k = some r →
      ∀ old ∈ r.fragments, ¬ Overlap old g) :
    SlotOk (k, accumulate s.now (s.lookup k) g z) := by
  refine ⟨zeroOk_accumulate ok k g z zero,
    accumulate_fragments ok k g z (fun f => f.ecn < 4) (fun _ slot => slot.2.1) ecn,
    accumulate_fragments ok k g z (fun f => f.finish ≤ 65535) (fun _ slot => slot.2.2.1) finish,
    accumulate_ends ok k g z ends, ?_, ?_⟩
  · intro a b c hk
    cases found : s.lookup k with
    | none =>
      simp only [accumulate]
      exact List.pairwise_singleton _ _
    | some r =>
      simp only [accumulate]
      refine List.pairwise_append.mpr ⟨(lookup_slotOk ok found).2.2.2.2.1 a b c hk,
        List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact apart a b c hk r found x hx
  · intro n _
    cases s.lookup k <;> simp [accumulate]

/-! ## The stored offset-zero fragments -/

theorem zero4_ok (cfg : Config) {p : List UInt8} (b : LinkCast) (wf : WellFormed4 p)
    (clean : Clean4 p) : ZeroOk (key4 p) (zero4of cfg p b) := by
  obtain ⟨long, _, ihl, inTotal, total, _⟩ := wf
  have ihlSmall : v4Ihl p < 16 := by unfold v4Ihl; omega
  have ihlSame : v4Ihl (datagram4 p) = v4Ihl p := by
    unfold v4Ihl datagram4
    rw [Reassembly6.byteAt_take _ _ _ (by omega)]
  have headerLength : (header4 p).length = v4Ihl p * 4 := by
    simp only [header4, List.length_take]
    omega
  have ihlHeader : v4Ihl (header4 p) = v4Ihl p := by
    change byteAt (p.take (v4Ihl p * 4)) 0 % 16 = byteAt p 0 % 16
    rw [Reassembly6.byteAt_take _ _ _ (by omega)]
  have totalSmall : v4TotalLength p < 65536 := by
    unfold v4TotalLength
    rw [Interface.be16_eq]
    have := Reassembly6.byteAt_lt p 2
    have := Reassembly6.byteAt_lt p (2 + 1)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 20 ≤ (header4 p).length
    omega
  · change 9 < (header4 p).length
    omega
  · intro a b' c d _
    refine ⟨?_, ?_, rfl, ?_⟩
    · change header4 p = header4 (datagram4 p)
      unfold header4
      rw [ihlSame]
      unfold datagram4
      rw [List.take_take, Nat.min_eq_left inTotal]
    · change (header4 p).length ≤ 60
      omega
    · change v4Protocol p = v4Protocol (datagram4 p)
      unfold v4Protocol datagram4
      rw [Reassembly6.byteAt_take _ _ _ (by omega)]
  · change 20 ≤ (datagram4 p).length
    simp only [datagram4, List.length_take]
    omega
  · intro a b' c d _
    refine ⟨?_, ?_, ?_⟩
    · change (header4 p).length = v4Ihl (header4 p) * 4
      rw [ihlHeader]
      exact headerLength
    · change optionFault (v4Ihl (header4 p) * 4) ((header4 (header4 p)).drop 20) 20 = none
      have same : header4 (header4 p) = header4 p := by
        change (header4 p).take (v4Ihl (header4 p) * 4) = header4 p
        rw [ihlHeader, ← headerLength, List.take_length]
      rw [same, ihlHeader]
      exact clean.1
    · change (datagram4 p).length ≤ 65535
      simp only [datagram4, List.length_take]
      omega
  · intro a b c key
    cases key
  · intro a b c key
    cases key

theorem zeroIf4_ok (cfg : Config) {p : List UInt8} (b : LinkCast) (g : Fragment)
    (wf : WellFormed4 p) (clean : Clean4 p) :
    ∀ zz, zeroIf4 cfg p b g = some zz → ZeroOk (key4 p) zz := by
  intro zz stored
  unfold zeroIf4 at stored
  split at stored
  · cases stored
    exact zero4_ok cfg b wf clean
  · cases stored

theorem zero6_ok (cfg : Config) {p : List UInt8} {limit fp f : Nat} (lm : Bool)
    (start : 40 ≤ fp) (named : f < fp) (inside : fp + 8 ≤ limit) (lim : limit ≤ p.length)
    (small : fp ≤ 40 + 65535) (six : 6 ≤ f) :
    ZeroOk (key6 p fp) (zero6of cfg p limit fp f lm) := by
  have headerLength : (zero6of cfg p limit fp f lm).header.length = fp := by
    simp only [zero6of, List.length_set, List.length_take]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [headerLength]
    exact start
  · rw [headerLength]
    exact named
  · intro a b c d key
    cases key
  · change 40 ≤ (p.take limit).length
    simp only [List.length_take]
    omega
  · intro a b c d key
    cases key
  · intro a b c _
    rw [headerLength]
    exact small
  · intro a b c _
    exact six

/-- A first fragment is queued only when the headers before its Fragment
header leave room for its data in a Payload Length of 65,535
(`Queueable`, RFC 8200 4.5). -/
theorem queueable_zero_small {cfg : Config} {p : List UInt8} {limit fp : Nat}
    (queueable : Queueable cfg p limit fp) (first : (piece6 p limit fp).start = 0) :
    fp ≤ 40 + 65535 := by
  have offset : fragOffset p fp = 0 := by
    simp only [piece6] at first
    omega
  have short := queueable.2.1
  simp only [offset, ↓reduceIte] at short
  omega

theorem zeroIf6_ok (cfg : Config) {p : List UInt8} {limit fp f : Nat} (lm : Bool)
    (g : Fragment) (start : 40 ≤ fp) (named : f < fp) (inside : fp + 8 ≤ limit)
    (lim : limit ≤ p.length) (small : g.start = 0 → fp ≤ 40 + 65535) (six : 6 ≤ f) :
    ∀ zz, zeroIf6 cfg p limit fp f lm g = some zz → ZeroOk (key6 p fp) zz := by
  intro zz stored
  unfold zeroIf6 at stored
  split at stored
  · cases stored
    exact zero6_ok cfg lm start named inside lim (small ‹_›) six
  · cases stored

theorem piece4_ecn (p : List UInt8) {g : Fragment} (shape : Shaped4 (piece4 p) g) : g.ecn < 4 := by
  rcases shape with same | ⟨_, cut⟩
  · subst same
    change byteAt p 1 % 4 < 4
    omega
  · subst cut
    change byteAt p 1 % 4 < 4
    omega

theorem piece6_ecn (p : List UInt8) (limit position : Nat) : (piece6 p limit position).ecn < 4 := by
  change byteAt p 1 / 16 % 4 < 4
  omega

/-- RFC 8200 4.5: a queued fragment leaves the Payload Length of the packet
reassembled from it within 65,535 octets. -/
theorem queueable_finish {cfg : Config} {p : List UInt8} {limit position : Nat}
    (q : Queueable cfg p limit position) : (piece6 p limit position).finish ≤ 65535 := by
  have small := q.2.1
  split at small <;> omega

/-! ## Every receive keeps them -/

theorem receive4_slotsOk {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') (ok : SlotsOk s) : SlotsOk s' := by
  cases h with
  | whole =>
      rename_i dispatch
      refine slotsOk_of_slots (dispatch4_slots dispatch) ?_
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with same | ⟨_, same⟩ <;> subst same
      · exact ok
      · exact slotsOk_put_none _ ok
  | finish =>
      rename_i dispatch
      exact slotsOk_of_slots (dispatch4_slots dispatch) (slotsOk_put_none _ ok)
  | keep =>
      have fits : 20 + _ ≤ limit4 cfg := ‹_›
      have ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last _ := ‹_›
      unfold limit4 at fits
      refine slotsOk_put _ _ ok ?_
      intro r eq
      cases eq
      exact slotOk_accumulate ok _ _ _ (piece4_ecn _ ‹Shaped4 _ _›)
        (zeroIf4_ok cfg _ _ ‹WellFormed4 _› ‹Clean4 _›) (by omega) ends
        (fun a b c h => by simp [key4] at h)
  | irregularAbandon | ecnConflict | finishOversize =>
      exact slotsOk_of_slots rfl (slotsOk_put_none _ ok)
  | badOption | sourceRouteFailed => exact slotsOk_of_slots (by simp) ok
  | _ => exact ok

theorem receive6_slotsOk {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s')
    (ok : SlotsOk s) (pos : 40 ≤ position) (fld : field < position) (lim : limit ≤ p.length)
    (six : 6 ≤ field) :
    SlotsOk s' := by
  induction h with
  | upper _ _ _ _ _ _ _ _ _ _ _ _ _ dispatch =>
      exact slotsOk_of_slots (Reassembly6.dispatch6_slots dispatch) ok
  | noNext | oversizeDrop | full | abandoned | duplicate | inconsistentDrop => exact ok
  | discard | problem | unaligned | tooLong | headless => exact slotsOk_of_slots (by simp) ok
  | atomic s s' p limit nh position field first lm fragmented fp f walked whole rest ih =>
      obtain ⟨after, before, inside⟩ :=
        Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ fld walked
      exact ih ok (by omega) (by omega) lim (by omega)
  | oversizeRemove | inconsistentRemove | ecnConflict | finishTooLong =>
      exact slotsOk_of_slots rfl (slotsOk_put_none _ ok)
  | overlap =>
      exact slotsOk_of_slots rfl (slotsOk_put _ _ ok (fun r' eq => by
        cases eq
        exact slotOk_abandon _ _))
  | keep s p limit nh position field first lm fragmented fp f walked queueable fits room clean
      incomplete =>
      obtain ⟨after, before, inside⟩ :=
        Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ fld walked
      refine slotsOk_put _ _ ok ?_
      intro r eq
      cases eq
      exact slotOk_accumulate ok _ _ _ (piece6_ecn p limit fp)
        (zeroIf6_ok cfg lm (piece6 p limit fp) (by omega) before inside lim
          (queueable_zero_small queueable)
          (Reassembly6.walk_fragment_six cfg p limit _ _ _ _ _ _ six (by omega) walked))
        (queueable_finish queueable) (fun r found => (clean r found).2.2)
        (fun _ _ _ _ r found old mem => (clean r found).2.1 old mem)
  | finish s s' p limit nh position field first lm fragmented fp f n z out code walked queueable
      fits room clean done sized reassembled ecn chosen rest ih =>
      obtain ⟨after, before, inside⟩ :=
        Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ fld walked
      have whole := zeroOk_accumulate ok (key6 p fp) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))
        (zeroIf6_ok cfg lm (piece6 p limit fp) (by omega) before inside lim
          (queueable_zero_small queueable)
          (Reassembly6.walk_fragment_six cfg p limit _ _ _ _ _ _ six (by omega) walked))
      obtain ⟨start, named, _, _, _, _, six'⟩ := whole z done.2.2
      change 40 ≤ z.header.length at start
      refine ih (slotsOk_put_none _ ok) start named ?_ (six' _ _ _ rfl)
      rw [Reassembly6.rebuildEcn6_length, reassembled.1]

theorem icmpDrain_slotsOk {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s')
    (ok : SlotsOk s) : SlotsOk s' :=
  slotsOk_of_slots (icmpDrain_slots h) ok

theorem transition_slotsOk {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (ok : SlotsOk s) : SlotsOk s' := by
  cases h with
  | packet4 =>
      rename_i receive handled
      exact icmpDrain_slotsOk handled (receive4_slotsOk receive ok)
  | packet6 =>
      rename_i wf addressed receive handled
      exact icmpDrain_slotsOk handled
        (receive6_slotsOk receive ok (Nat.le_refl 40) (by omega) wf.2.2 (by omega))
  | tick =>
      rename_i later handled
      refine icmpDrain_slotsOk handled ?_
      intro e mem
      simp only [Machine.tick_eq, List.mem_filter] at mem
      exact ok e mem.1
  | tickFull =>
      intro e mem
      simp only [Machine.expire_eq, List.mem_filter] at mem
      exact ok e mem.1
  | finishFull4 => exact slotsOk_of_slots rfl (slotsOk_put_none _ ok)
  | portUnreachable4 | portUnreachable6 =>
      rename_i handled
      exact icmpDrain_slotsOk handled (slotsOk_of_slots (by simp [Machine.forgetDelivery]) ok)
  | _ => exact ok

theorem admitted_slotsOk {cfg : Config} {s s' : Machine} {m : Message}
    (h : Admitted cfg s m s') (ok : SlotsOk s) : SlotsOk s' := by
  cases h with
  | accept action => exact transition_slotsOk action ok
  | congested => exact ok

end IpSpec

#print axioms IpSpec.receive4_slotsOk
#print axioms IpSpec.queueable_zero_small
#print axioms IpSpec.receive6_slotsOk
#print axioms IpSpec.transition_slotsOk
#print axioms IpSpec.admitted_slotsOk

import Ip.Facts.HostRules
import Ip.Facts.IdentificationUnique
import Ip.Spec.Machines

section

namespace FictionetSpec.Ip.Host
namespace Witness

/-! ## Octets

Big-endian reads over octets written by `natBytes`, used by the encoders'
proofs (`crates/protocols/ip`). -/

theorem beNat_append_left (p r : List UInt8) (n : Nat) :
    beNat (p ++ r) p.length n = beNat r 0 n := by
  unfold beNat
  congr 1
  funext acc k
  simp [byteAt, List.getElem?_append_right]

theorem be32_natBytes (x : Nat) (r : List UInt8) : be32 (natBytes 4 x ++ r) 0 = x % 2 ^ 32 := by
  simp only [be32, beNat, natBytes, byteAt, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat', Nat.zero_add]
  omega

theorem be32_at (p : List UInt8) (x : Nat) (r : List UInt8) :
    be32 (p ++ natBytes 4 x ++ r) p.length = x % 2 ^ 32 := by
  rw [List.append_assoc]
  unfold be32
  rw [beNat_append_left]
  exact be32_natBytes x r

theorem natBytes_length (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

end Witness
end FictionetSpec.Ip.Host
namespace FictionetSpec.Ip
namespace Witness
theorem counter_sends (base : Ipv4Datagram) (count : Nat) :
    (counterTrace base count).length = count := by
  simp [counterTrace]

theorem counter_identification_unique (base : Ipv4Datagram) (lifetime count : Nat)
    (positive : 0 < lifetime) (bounded : lifetime ≤ 2 ^ 16) :
    Ipv4IdentificationUnique lifetime (counterTrace base count) := by
  refine Ipv4IdentificationUnique.iff_pairs.mpr ⟨positive, ?_⟩
  intro i j t1 t2 d1 d2 ne hi hj _ _ before within same
  simp only [counterTrace, List.getElem?_map, Option.map_eq_some_iff] at hi hj
  obtain ⟨n1, hn1, e1⟩ := hi
  obtain ⟨n2, hn2, e2⟩ := hj
  obtain ⟨_, hn1'⟩ := List.getElem?_eq_some_iff.mp hn1
  obtain ⟨_, hn2'⟩ := List.getElem?_eq_some_iff.mp hn2
  simp only [List.getElem_range] at hn1' hn2'
  subst hn1' hn2'
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl⟩ := e2
  have := same.2.2.2
  simp only [counterDatagram] at this
  have eq := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat] at eq
  omega

end Witness
end FictionetSpec.Ip

end

namespace FictionetSpec.Ip

/-- The active generation for a source, destination and protocol, read as
the time it is held until and the number of Identifications issued. -/
abbrev Ipv4IdWindows := (Nat × Nat × Nat) → Option (Nat × Nat)

def Ipv4IdKey (d : Ipv4Datagram) : Nat × Nat × Nat :=
  (d.header.src.toNat, d.header.dst.toNat, d.header.protocol.toNat)

/-- A generation assigns 1 through 65535 and then 0. -/
def Ipv4IdRank (id : BitVec 16) : Nat :=
  if id.toNat = 0 then 65536 else id.toNat

theorem Ipv4IdRank.of_issue {n : Nat} (pos : 0 < n) (bound : n ≤ 65536) :
    Ipv4IdRank (BitVec.ofNat 16 n) = n := by
  simp only [Ipv4IdRank, BitVec.toNat_ofNat]
  split <;> omega

private theorem sent4_get_append {s : List (Nat × Nat × Ipv4Datagram)} {t l u m i : Nat}
    {d e : Ipv4Datagram} (h : (s ++ [(t, l, d)])[i]? = some (u, m, e)) :
    s[i]? = some (u, m, e) ∨ (i = s.length ∧ t = u ∧ l = m ∧ d = e) := by
  by_cases lt : i < s.length
  · exact Or.inl (by rwa [List.getElem?_append_left lt] at h)
  · have bound := (List.getElem?_eq_some_iff.mp h).choose
    simp at bound
    have eq : i = s.length := by omega
    subst i
    right
    simpa [List.getElem?_append_right] using h

/-- A fresh non-atomic ID excludes both orderings of a pair of sends: one sent
before it within its own lifetime, and one sent at the same time or later
within the new send's lifetime. Atomic sends require no ID reservation. -/
theorem Ipv4IdentificationUniqueEach.append {now life : Nat} {s : List (Nat × Nat × Ipv4Datagram)}
    {d : Ipv4Datagram} (unique : Ipv4IdentificationUniqueEach s) (alive : 0 < life)
    (fresh : ∀ u m e, (u, m, e) ∈ s → ¬ Ipv4Atomic e → ¬ Ipv4Atomic d →
      (u ≤ now ∧ now < u + m ∨ now ≤ u ∧ u < now + life) → ¬ SameIpv4Datagram e d) :
    Ipv4IdentificationUniqueEach (s ++ [(now, life, d)]) := by
  refine ⟨?_, ?_⟩
  · intro t l e mem
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at mem
    rcases mem with old | ⟨_, rfl, _⟩
    · exact unique.1 t l e old
    · exact alive
  intro i j t u l m a b ne hi hj na nb order live same
  rcases sent4_get_append hi with oldi | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases sent4_get_append hj with oldj | ⟨rfl, rfl, rfl, rfl⟩
  · exact unique.2 i j t u l m a b ne oldi oldj na nb order live same
  · exact fresh _ _ _ (List.mem_of_getElem? oldi) na nb (.inl ⟨order, live⟩) same
  · exact fresh _ _ _ (List.mem_of_getElem? oldj) nb na (.inr ⟨order, live⟩)
      ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, same.2.2.2.symm⟩
  · exact ne rfl

theorem Ipv4IdentificationUniqueEach.append_atomic {life : Nat} {s : List (Nat × Nat × Ipv4Datagram)}
    {d : Ipv4Datagram} (unique : Ipv4IdentificationUniqueEach s) (now : Nat) (alive : 0 < life)
    (atomic : Ipv4Atomic d) : Ipv4IdentificationUniqueEach (s ++ [(now, life, d)]) :=
  unique.append alive fun _ _ _ _ _ nonAtomic => absurd atomic nonAtomic

/-- Preserve uniqueness over the entire send history. Each send still within its own
lifetime belongs to the issued prefix of its tuple's current generation, and the
generation is held at least until that lifetime ends or the clock reaches `cap`, a
time it never reaches. -/
structure Ipv4IdHistory (cap now : Nat) (windows : Ipv4IdWindows)
    (sent : List (Nat × Nat × Ipv4Datagram)) : Prop where
  unique : Ipv4IdentificationUniqueEach sent
  covered : ∀ t l d, (t, l, d) ∈ sent → ¬ Ipv4Atomic d → now < t + l →
    ∃ held issued, windows (Ipv4IdKey d) = some (held, issued) ∧
      min (t + l) cap ≤ held ∧ Ipv4IdRank d.header.identification ≤ issued

namespace Ipv4IdHistory

variable {cap now : Nat} {windows next : Ipv4IdWindows} {sent : List (Nat × Nat × Ipv4Datagram)}

theorem empty : Ipv4IdHistory cap now windows [] :=
  ⟨⟨by simp, by simp⟩, by simp⟩

/-- The clock advances. -/
theorem advance (h : Ipv4IdHistory cap now windows sent) {later : Nat} (le : now ≤ later) :
    Ipv4IdHistory cap later windows sent :=
  ⟨h.unique, fun t l d mem nonAtomic live => h.covered t l d mem nonAtomic (by omega)⟩

theorem append_atomic (h : Ipv4IdHistory cap now windows sent) (time : Nat) {life : Nat}
    (alive : 0 < life) {d : Ipv4Datagram} (atomic : Ipv4Atomic d) :
    Ipv4IdHistory cap now windows (sent ++ [(time, life, d)]) := by
  refine ⟨h.unique.append_atomic time alive atomic, ?_⟩
  intro t l e mem nonAtomic live
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at mem
  rcases mem with old | ⟨rfl, rfl, rfl⟩
  · exact h.covered _ _ _ old nonAtomic live
  · exact absurd atomic nonAtomic

/-- A live entry may be retained or extended. An idle entry can be
reclaimed once the time it is held until has passed. -/
theorem preserve (h : Ipv4IdHistory cap now windows sent) (early : now < cap)
    (keep : ∀ k held n, windows k = some (held, n) → now < held →
      ∃ held' n', next k = some (held', n') ∧ min held cap ≤ held' ∧ n ≤ n') :
    Ipv4IdHistory cap now next sent := by
  refine ⟨h.unique, ?_⟩
  intro t l d mem nonAtomic live
  obtain ⟨held, n, entry, lasts, rank⟩ := h.covered t l d mem nonAtomic live
  obtain ⟨held', n', entry', longer, count⟩ := keep _ held n entry (by omega)
  exact ⟨held', n', entry', by omega, Nat.le_trans rank count⟩

/-- A reservation extends the current generation for this tuple, held at least as
long as before and for the new send's lifetime. It can start a new generation or
displace another tuple only when the affected entry is no longer held. -/
theorem issue (h : Ipv4IdHistory cap now windows sent) (early : now < cap)
    {d : Ipv4Datagram} {issued life held' : Nat}
    (pos : 0 < issued) (bound : issued ≤ 65536) (alive : 0 < life)
    (id : d.header.identification = BitVec.ofNat 16 issued)
    (written : next (Ipv4IdKey d) = some (held', issued))
    (lasts : min (now + life) cap ≤ held')
    (keeps : ∀ held n, windows (Ipv4IdKey d) = some (held, n) → now < held → min held cap ≤ held')
    (increment : ∀ held n, windows (Ipv4IdKey d) = some (held, n) → now < held →
      issued = n + 1)
    (other : ∀ k held n, k ≠ Ipv4IdKey d → windows k = some (held, n) →
      now < held → next k = some (held, n)) :
    Ipv4IdHistory cap now next (sent ++ [(now, life, d)]) := by
  have rank : Ipv4IdRank d.header.identification = issued := by
    rw [id, Ipv4IdRank.of_issue pos bound]
  constructor
  · apply h.unique.append alive
    intro t m e mem nonAtomic _ window same
    have live : now < t + m := by
      rcases window with ⟨_, live⟩ | ⟨order, _⟩
      · exact live
      · have := h.unique.1 t m e mem
        omega
    obtain ⟨held, n, entry, lasts, old⟩ := h.covered t m e mem nonAtomic live
    have key : Ipv4IdKey e = Ipv4IdKey d := by
      simp only [Ipv4IdKey, same.1, same.2.1, same.2.2.1]
    rw [key] at entry
    have := increment held n entry (by omega)
    rw [same.2.2.2, rank] at old
    omega
  · intro t m e mem nonAtomic live
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at mem
    rcases mem with old | ⟨rfl, rfl, rfl⟩
    · obtain ⟨held, n, entry, longer, oldRank⟩ := h.covered t m e old nonAtomic live
      by_cases key : Ipv4IdKey e = Ipv4IdKey d
      · rw [key] at entry ⊢
        have := increment held n entry (by omega)
        have := keeps held n entry (by omega)
        exact ⟨held', issued, written, by omega, by omega⟩
      · exact ⟨held, n, other _ held n key entry (by omega), longer, oldRank⟩
    · exact ⟨held', issued, written, lasts, Nat.le_of_eq rank⟩

end Ipv4IdHistory
end FictionetSpec.Ip

import Ip.Facts.HostRules
import Ip.Spec.Machines

section

namespace FictionetSpec.Ip.Host
namespace Witness

/-! ## Octets

Big-endian reads over octets written by `natBytes`, used by the encoders'
proofs (`protocols/ip`). -/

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
  refine ⟨positive, ?_⟩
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
the last issue time and number of Identifications issued. -/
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

private theorem sent4_get_append {s : List (Nat × Ipv4Datagram)} {t u i : Nat}
    {d e : Ipv4Datagram} (h : (s ++ [(t, d)])[i]? = some (u, e)) :
    s[i]? = some (u, e) ∨ (i = s.length ∧ t = u ∧ d = e) := by
  by_cases lt : i < s.length
  · exact Or.inl (by rwa [List.getElem?_append_left lt] at h)
  · have bound := (List.getElem?_eq_some_iff.mp h).choose
    simp at bound
    have eq : i = s.length := by omega
    subst i
    right
    simpa [List.getElem?_append_right] using h

/-- A fresh non-atomic ID excludes both orderings of a pair of sends at
the same instant. Atomic sends require no ID reservation. -/
theorem Ipv4IdentificationUnique.append {mdl now : Nat} {s : List (Nat × Ipv4Datagram)}
    {d : Ipv4Datagram} (unique : Ipv4IdentificationUnique mdl s)
    (fresh : ∀ u e, (u, e) ∈ s → ¬ Ipv4Atomic e → ¬ Ipv4Atomic d →
      now < u + mdl → ¬ SameIpv4Datagram e d) :
    Ipv4IdentificationUnique mdl (s ++ [(now, d)]) := by
  refine ⟨unique.1, ?_⟩
  intro i j t u a b ne hi hj na nb order live same
  rcases sent4_get_append hi with oldi | ⟨rfl, rfl, rfl⟩ <;>
    rcases sent4_get_append hj with oldj | ⟨rfl, rfl, rfl⟩
  · exact unique.2 i j t u a b ne oldi oldj na nb order live same
  · exact fresh _ _ (List.mem_of_getElem? oldi) na nb live same
  · have pos := unique.1
    exact fresh _ _ (List.mem_of_getElem? oldj) nb na (by omega)
      ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, same.2.2.2.symm⟩
  · exact ne rfl

theorem Ipv4IdentificationUnique.append_atomic {mdl : Nat} {s : List (Nat × Ipv4Datagram)}
    {d : Ipv4Datagram} (unique : Ipv4IdentificationUnique mdl s) (now : Nat)
    (atomic : Ipv4Atomic d) : Ipv4IdentificationUnique mdl (s ++ [(now, d)]) :=
  unique.append fun _ _ _ _ nonAtomic => absurd atomic nonAtomic

/-- Preserve uniqueness over the entire send history. Each live non-atomic
send also belongs to the issued prefix of its tuple's current generation. -/
structure Ipv4IdHistory (mdl now : Nat) (windows : Ipv4IdWindows)
    (sent : List (Nat × Ipv4Datagram)) : Prop where
  unique : Ipv4IdentificationUnique mdl sent
  covered : ∀ t d, (t, d) ∈ sent → ¬ Ipv4Atomic d → now < t + mdl →
    ∃ last issued, windows (Ipv4IdKey d) = some (last, issued) ∧
      t ≤ last ∧ last ≤ now ∧ Ipv4IdRank d.header.identification ≤ issued

namespace Ipv4IdHistory

variable {mdl now : Nat} {windows next : Ipv4IdWindows} {sent : List (Nat × Ipv4Datagram)}

theorem empty (pos : 0 < mdl) : Ipv4IdHistory mdl now windows [] :=
  ⟨⟨pos, by simp⟩, by simp⟩

theorem advance (h : Ipv4IdHistory mdl now windows sent) {later : Nat} (le : now ≤ later) :
    Ipv4IdHistory mdl later windows sent := by
  refine ⟨h.unique, ?_⟩
  intro t d mem nonAtomic live
  obtain ⟨last, n, entry, lower, upper, rank⟩ := h.covered t d mem nonAtomic (by omega)
  exact ⟨last, n, entry, lower, Nat.le_trans upper le, rank⟩

theorem append_atomic (h : Ipv4IdHistory mdl now windows sent) (time : Nat) {d : Ipv4Datagram}
    (atomic : Ipv4Atomic d) : Ipv4IdHistory mdl now windows (sent ++ [(time, d)]) := by
  refine ⟨h.unique.append_atomic time atomic, ?_⟩
  intro t e mem nonAtomic live
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at mem
  rcases mem with old | ⟨rfl, rfl⟩
  · exact h.covered _ _ old nonAtomic live
  · exact absurd atomic nonAtomic

/-- A live entry may be retained or extended. An idle entry can be
reclaimed once its last issue time is at least one lifetime in the past. -/
theorem preserve (h : Ipv4IdHistory mdl now windows sent)
    (keep : ∀ k last n, windows k = some (last, n) → now < last + mdl →
      ∃ last' n', next k = some (last', n') ∧ last ≤ last' ∧ last' ≤ now ∧ n ≤ n') :
    Ipv4IdHistory mdl now next sent := by
  refine ⟨h.unique, ?_⟩
  intro t d mem nonAtomic live
  obtain ⟨last, n, entry, lower, _, rank⟩ := h.covered t d mem nonAtomic live
  obtain ⟨last', n', entry', le, upper, count⟩ := keep _ last n entry (by omega)
  exact ⟨last', n', entry', Nat.le_trans lower le, upper, Nat.le_trans rank count⟩

/-- A reservation extends the current generation for this tuple. It can
start a new generation or displace another tuple only when the affected
entry has expired. -/
theorem issue (h : Ipv4IdHistory mdl now windows sent) {d : Ipv4Datagram} {issued : Nat}
    (pos : 0 < issued) (bound : issued ≤ 65536)
    (id : d.header.identification = BitVec.ofNat 16 issued)
    (written : next (Ipv4IdKey d) = some (now, issued))
    (increment : ∀ last n, windows (Ipv4IdKey d) = some (last, n) → now < last + mdl →
      issued = n + 1)
    (other : ∀ k last n, k ≠ Ipv4IdKey d → windows k = some (last, n) →
      now < last + mdl → next k = some (last, n)) :
    Ipv4IdHistory mdl now next (sent ++ [(now, d)]) := by
  have rank : Ipv4IdRank d.header.identification = issued := by
    rw [id, Ipv4IdRank.of_issue pos bound]
  constructor
  · apply h.unique.append
    intro t e mem nonAtomic _ live same
    obtain ⟨last, n, entry, lower, _, old⟩ := h.covered t e mem nonAtomic live
    have key : Ipv4IdKey e = Ipv4IdKey d := by
      simp only [Ipv4IdKey, same.1, same.2.1, same.2.2.1]
    rw [key] at entry
    have := increment last n entry (by omega)
    rw [same.2.2.2, rank] at old
    omega
  · intro t e mem nonAtomic live
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at mem
    rcases mem with old | ⟨rfl, rfl⟩
    · obtain ⟨last, n, entry, lower, upper, oldRank⟩ := h.covered t e old nonAtomic live
      by_cases key : Ipv4IdKey e = Ipv4IdKey d
      · rw [key] at entry ⊢
        have := increment last n entry (by omega)
        exact ⟨now, issued, written, Nat.le_trans lower upper, Nat.le_refl _, by omega⟩
      · exact ⟨last, n, other _ last n key entry (by omega), lower, upper, oldRank⟩
    · exact ⟨_, issued, written, Nat.le_refl _, Nat.le_refl _, Nat.le_of_eq rank⟩

end Ipv4IdHistory
end FictionetSpec.Ip

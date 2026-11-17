import IpEngineSpec

/-!
# IPv6 reassembly: the engine against the protocol spec's contract

RFC 8200 sections 4.5 and 5, RFC 5722 and RFC 3168 section 5.3. The protocol
spec states reassembly on whole received fragment packets
(`FictionetSpec.Ip.Ipv6Fragment`, `Ipv6Reassembly`). The engine keeps less: the
data of each fragment with its offset (`IpSpec.Fragment`) and the headers of
the offset-zero fragment (`IpSpec.Zero`). This file joins the two.

`Arrival` is one fragment packet as the engine received it. `Held` relates a
reassembly the engine holds to the list of arrivals that built it. Every
engine step keeps that relation (`tracked_transition`), and `Receive6.keep`
extends the list by exactly the packet it was given (`held_accumulate`).
-/

namespace IpSpec
namespace Reassembly6

open FictionetSpec.Ip (byteAt be16 slice natBytes overwrite Ipv6Fragment Ipv6Reassembly
  Ipv6Overlap SameIpv6Packet EcnReassembly v6TrafficClass Ipv6ReassemblyReport
  Ipv6ReassemblyAbandon)
open Interface (addr6 be16_eq)

/-! ## Octet lemmas -/

theorem byteAt_lt (b : List UInt8) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some v => have := v.toNat_lt; simpa using this

theorem byteAt_take (b : List UInt8) (i n : Nat) (h : i < n) :
    byteAt (b.take n) i = byteAt b i := by
  unfold byteAt; rw [List.getElem?_take_of_lt h]

theorem byteAt_set_ne (l : List UInt8) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    byteAt (l.set i v) j = byteAt l j := by
  unfold byteAt; rw [List.getElem?_set_ne h]

theorem byteAt_set_self (l : List UInt8) (i : Nat) (v : UInt8) (h : i < l.length) :
    byteAt (l.set i v) i = v.toNat := by
  unfold byteAt; rw [List.getElem?_set_self h]; rfl

theorem byteAt_append (a b : List UInt8) (i : Nat) (h : i < a.length) :
    byteAt (a ++ b) i = byteAt a i := by
  unfold byteAt; rw [List.getElem?_append_left h]

theorem overwrite_one (l : List UInt8) (i : Nat) (v : UInt8) (h : i < l.length) :
    overwrite l i [v] = l.set i v := by
  simp [overwrite, List.set_eq_take_append_cons_drop, h]

theorem overwrite_two (l : List UInt8) (i : Nat) (v w : UInt8) (h : i + 1 < l.length) :
    overwrite l i [v, w] = (l.set i v).set (i + 1) w := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      cases l with
      | nil => simp at h
      | cons b rest => simp [overwrite]
    | succ i =>
      have step := ih i (by simpa using h)
      simp only [overwrite] at step ⊢
      simpa using step

theorem natBytes_two (x : Nat) : natBytes 2 x = [UInt8.ofNat (x / 256), UInt8.ofNat x] := by
  simp only [natBytes, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.reduceSub, Nat.pow_zero, Nat.pow_one, Nat.div_one,
    List.cons.injEq, and_true]
  constructor <;> (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

/-- The Traffic Class ECN bits read from the octets before the Fragment header
are those of the packet. -/
theorem ecn_take (p : List UInt8) (n : Nat) (h : 2 ≤ n) :
    v6TrafficClass (p.take n) % 4 = byteAt p 1 / 16 % 4 := by
  have b0 := byteAt_lt p 0
  have b1 := byteAt_lt p 1
  simp only [v6TrafficClass, be16_eq, byteAt_take p 0 n (by omega), byteAt_take p 1 n (by omega)]
  omega

/-- The reassembled packet is the rebuilt headers followed by the data. -/
theorem rebuild_split (z : Zero) (out : List UInt8) (code : Nat) (h : 40 ≤ z.header.length) :
    rebuildEcn6 z out code =
      ((z.header.set 4 (UInt8.ofNat ((z.header.length + out.length - 40) / 256))).set 5
          (UInt8.ofNat (z.header.length + out.length - 40))).set 1
        (UInt8.ofNat (byteAt z.header 1 / 64 * 64 + code * 16 + byteAt z.header 1 % 16)) ++
        out := by
  simp only [rebuildEcn6, rebuild, List.length_append]
  rw [List.set_append_left 4 _ (by omega),
    List.set_append_left 5 _ (by rw [List.length_set]; omega),
    List.set_append_left 1 _ (by rw [List.length_set, List.length_set]; omega)]

/-- The headers of the rebuilt packet are the protocol spec's: the offset-zero
fragment's, with the Next Header that named the Fragment header replaced, the
Payload Length set, and the combined ECN codepoint. -/
theorem header_eq (P : List UInt8) (f : Nat) (nh : UInt8) (pl code : Nat)
    (hf : f < P.length) (hl : 40 ≤ P.length) :
    ((((P.set f nh).set 4 (UInt8.ofNat (pl / 256))).set 5 (UInt8.ofNat pl)).set 1
      (UInt8.ofNat (byteAt (P.set f nh) 1 / 64 * 64 + code * 16 + byteAt (P.set f nh) 1 % 16))) =
    overwrite (overwrite (overwrite P f [nh]) 4 (natBytes 2 pl)) 1
      [UInt8.ofNat (byteAt (overwrite (overwrite P f [nh]) 4 (natBytes 2 pl)) 1 / 64 * 64 +
        code * 16 + byteAt (overwrite (overwrite P f [nh]) 4 (natBytes 2 pl)) 1 % 16)] := by
  have one : overwrite P f [nh] = P.set f nh := overwrite_one P f nh hf
  have two : overwrite (P.set f nh) 4 (natBytes 2 pl) =
      ((P.set f nh).set 4 (UInt8.ofNat (pl / 256))).set 5 (UInt8.ofNat pl) := by
    rw [natBytes_two, overwrite_two _ 4 _ _ (by rw [List.length_set]; omega)]
  rw [one, two, overwrite_one _ 1 _ (by simp only [List.length_set]; omega),
    byteAt_set_ne _ 5 1 _ (by omega), byteAt_set_ne _ 4 1 _ (by omega)]

/-- The ECN codepoint of the rebuilt packet is the combined one. -/
theorem rebuilt_ecn (z : Zero) (out : List UInt8) (code : Nat) (h : 40 ≤ z.header.length)
    (small : code < 4) : v6TrafficClass (rebuildEcn6 z out code) % 4 = code := by
  have b0 := byteAt_lt z.header 0
  have b1 := byteAt_lt z.header 1
  rw [rebuild_split z out code h]
  simp only [v6TrafficClass, be16_eq]
  rw [byteAt_append _ _ 0 (by simp only [List.length_set]; omega),
    byteAt_append _ _ 1 (by simp only [List.length_set]; omega),
    byteAt_set_ne _ 1 0 _ (by omega),
    byteAt_set_self _ 1 _ (by simp only [List.length_set]; omega)]
  simp only [UInt8.toNat_ofNat']
  have c0 := byteAt_lt ((z.header.set 4 (UInt8.ofNat ((z.header.length + out.length - 40) / 256))).set 5
    (UInt8.ofNat (z.header.length + out.length - 40))) 0
  omega

/-! ## Arrivals and what the engine holds -/

/-- One fragment packet as the engine received it: the engine's clock in
milliseconds, the octets, the end of the packet (`limit`), the offset of the
Fragment header (`position`) and of the Next Header octet that named it
(`field`), as `Receive6` reads them. -/
structure Arrival where
  time : Nat
  packet : List UInt8
  limit : Nat
  position : Nat
  field : Nat

/-- What the engine keeps of the arrival. -/
def Arrival.piece (a : Arrival) : Fragment := piece6 a.packet a.limit a.position

/-- The arrival as the protocol spec's reassembly reads a received fragment.
The protocol counts arrival time in seconds. -/
def Arrival.fragment (a : Arrival) : Ipv6Fragment :=
  { arrival := a.time / 1000
    src := addr6 (source6 a.packet)
    dst := addr6 (destination6 a.packet)
    ident := BitVec.ofNat 32 (fragId a.packet a.position)
    perFragment := a.packet.take a.position
    nhField := a.field
    nextHeader := fragNext a.packet a.position
    offset := fragOffset a.packet a.position
    more := fragMore a.packet a.position
    data := slice a.packet (a.position + 8) (a.limit - (a.position + 8)) }

/-- The Fragment header lies after the 40-octet IPv6 header and inside the
packet, and the Next Header octet that named it lies before it. -/
def Arrival.Ok (a : Arrival) : Prop :=
  40 ≤ a.position ∧ a.field < a.position ∧ a.position + 8 ≤ a.limit ∧ a.limit ≤ a.packet.length

/-- The reassembly `r` the engine holds under key `k` was built from exactly
the arrivals `got`, in order. -/
structure Held (cfg : Config) (k : Key) (r : Reassembly) (got : List Arrival) : Prop where
  pieces : r.fragments = got.map Arrival.piece
  ok : ∀ a ∈ got, a.Ok ∧ key6 a.packet a.position = k ∧
    r.first ≤ a.time ∧ a.time < r.first + 60000
  zero : ∀ z, r.zero = some z → ∃ a ∈ got, ∃ lm, fragOffset a.packet a.position = 0 ∧
    z = zero6of cfg a.packet a.limit a.position a.field lm
  ends : ∀ n, r.last = some n →
    (∀ f ∈ r.fragments, f.finish ≤ n ∧ (f.more = false → f.finish = n)) ∧
    ∃ f ∈ r.fragments, f.more = false ∧ f.finish = n
  open' : r.last = none → ∀ f ∈ r.fragments, f.more = true
  apart : r.fragments.Pairwise (fun a b => ¬ Overlap a b)

theorem overlap_symm {a b : Fragment} (h : Overlap a b) : Overlap b a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem apart_mem {l : List Fragment} (h : l.Pairwise (fun a b => ¬ Overlap a b))
    {f g : Fragment} (hf : f ∈ l) (hg : g ∈ l) (ne : f ≠ g) : ¬ Overlap f g := by
  induction l with
  | nil => cases hf
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hf with fx | fin <;> rcases List.mem_cons.mp hg with gx | gin
    · exact absurd (fx.trans gx.symm) ne
    · rw [fx]; exact h.1 g gin
    · rw [gx]; exact fun o => h.1 f fin (overlap_symm o)
    · exact ih h.2 fin gin

theorem apart_index {l : List Fragment} (h : l.Pairwise (fun a b => ¬ Overlap a b))
    {i j : Nat} {x y : Fragment} (ne : i ≠ j) (hx : l[i]? = some x) (hy : l[j]? = some y) :
    ¬ Overlap x y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact h i j hi hj lt
  · exact fun o => h j i hj hi gt (overlap_symm o)

theorem byteAt_some {f : Fragment} {position : Nat} {b : UInt8}
    (h : f.byteAt position = some b) :
    f.start ≤ position ∧ position < f.finish ∧ f.bytes[position - f.start]? = some b := by
  unfold Fragment.byteAt at h
  split at h
  · obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by omega, by simp only [Fragment.finish]; omega, h⟩
  · cases h

theorem placed (out bytes : List UInt8) (s : Nat)
    (h : ∀ i, i < bytes.length → out[s + i]? = bytes[i]?) :
    (out.drop s).take bytes.length = bytes := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_drop]; exact h i ‹_›
  · rw [List.getElem?_eq_none (by omega)]

/-- RFC 8200 4.5, soundness: when the engine completes a reassembly, the packet
it goes on to process is the protocol spec's `Ipv6Reassembly` of the fragments
received for it: same source, destination and Identification; no two overlap;
every octet up to the end set by the last fragment is covered; all arrived
within 60 seconds of the first; the headers are the offset-zero fragment's
with the Fragment header's Next Header, the computed Payload Length and the
combined ECN codepoint (RFC 3168 5.3); and every fragment's data sits at its
offset. `solid` says no received fragment was empty; see
`empty_fragment_differs` for the case it excludes. -/
theorem held_reassembly {cfg : Config} {k : Key} {r : Reassembly} {got : List Arrival}
    (held : Held cfg k r got) {n : Nat} {z : Zero} {out : List UInt8} {code : Nat}
    (done : Finished r n z) (sized : z.header.length - 40 + n ≤ 65535)
    (built : Reassembles r.fragments n out) (ecn : ReassemblyEcn r.fragments code)
    (solid : ∀ a ∈ got, a.piece.bytes ≠ []) (dropDuplicates : Bool) :
    Ipv6Reassembly dropDuplicates (got.map Arrival.fragment) (rebuildEcn6 z out code) := by
  obtain ⟨last, complete, zero⟩ := done
  obtain ⟨a0, m0, lm, off0, zeq⟩ := held.zero z zero
  obtain ⟨ends, fl, mfl, lmore, lfin⟩ := held.ends n last
  rw [held.pieces] at mfl
  obtain ⟨al, ml, rfl⟩ := List.mem_map.mp mfl
  have piece_mem : ∀ x ∈ got, x.piece ∈ r.fragments := fun x hx => by
    rw [held.pieces]; exact List.mem_map_of_mem hx
  have ok0 : a0.Ok := (held.ok a0 m0).1
  have pfl : (a0.packet.take a0.position).length = a0.position := by
    unfold Arrival.Ok at ok0; rw [List.length_take]; omega
  have hz : z.header = (a0.packet.take a0.position).set a0.field
      (UInt8.ofNat (fragNext a0.packet a0.position)) := by rw [zeq]; rfl
  have hlen : z.header.length = a0.position := by rw [hz, List.length_set, pfl]
  have long : 40 ≤ z.header.length := by unfold Arrival.Ok at ok0; omega
  have stopn : al.fragment.stop = n := lfin
  have outn : out.length = n := built.1
  have tc := rebuilt_ecn z out code long ecn.1
  unfold Ipv6Reassembly
  refine ⟨a0.fragment, al.fragment, List.mem_map_of_mem m0, off0, List.mem_map_of_mem ml, lmore,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    have same : key6 x.packet x.position = key6 y.packet y.position :=
      (held.ok x hx).2.1.trans (held.ok y hy).2.1.symm
    simp only [key6, Key.v6.injEq] at same
    exact ⟨congrArg addr6 same.1, congrArg addr6 same.2.1,
      congrArg (BitVec.ofNat 32) same.2.2⟩
  · intro i j a c ne hi hj over
    rw [List.getElem?_map] at hi hj
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hj
    have px : (got.map Arrival.piece)[i]? = some x.piece := by rw [List.getElem?_map, hx]; rfl
    have py : (got.map Arrival.piece)[j]? = some y.piece := by rw [List.getElem?_map, hy]; rfl
    have separate : (got.map Arrival.piece).Pairwise (fun a b => ¬ Overlap a b) := by
      rw [← held.pieces]; exact held.apart
    have sx := List.length_pos_iff.mpr (solid x (List.mem_of_getElem? hx))
    have sy := List.length_pos_iff.mpr (solid y (List.mem_of_getElem? hy))
    exact apart_index separate ne px py
      ⟨by simp only [Fragment.finish]; omega, by simp only [Fragment.finish]; omega,
        over.1, over.2.1⟩
  · intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    have fin : x.piece.finish ≤ n := (ends x.piece (piece_mem x hx)).1
    show x.piece.finish ≤ al.fragment.stop
    omega
  · intro f hf more
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    have fin : x.piece.finish = n := (ends x.piece (piece_mem x hx)).2 more
    show x.piece.finish = al.fragment.stop
    omega
  · intro position inside
    obtain ⟨n', hn', covered⟩ := complete
    have same : n' = n := Option.some.inj (hn'.symm.trans last)
    subst same
    obtain ⟨g, hg, low, high⟩ := covered position (by omega)
    rw [held.pieces] at hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    exact ⟨x.fragment, List.mem_map_of_mem hx, low, high⟩
  · intro a ha c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    have tx := (held.ok x hx).2.2
    have ty := (held.ok y hy).2.2
    show y.time / 1000 ≤ x.time / 1000 + 60
    omega
  · have codes : (got.map Arrival.fragment).map (fun f => v6TrafficClass f.perFragment % 4) =
        r.fragments.map Fragment.ecn := by
      rw [held.pieces, List.map_map, List.map_map]
      apply List.map_congr_left
      intro x hx
      have okx := (held.ok x hx).1
      unfold Arrival.Ok at okx
      exact ecn_take x.packet x.position (by omega)
    rw [codes, tc]
    exact ecn
  · dsimp only
    rw [tc]
    have fields : a0.fragment.perFragment = a0.packet.take a0.position ∧
        a0.fragment.nhField = a0.field ∧
        a0.fragment.nextHeader = fragNext a0.packet a0.position := ⟨rfl, rfl, rfl⟩
    rw [fields.1, fields.2.1, fields.2.2, pfl, stopn]
    have split := rebuild_split z out code long
    rw [hlen, outn] at split
    have rebuiltLength : (((z.header.set 4 (UInt8.ofNat ((a0.position + n - 40) / 256))).set 5
        (UInt8.ofNat (a0.position + n - 40))).set 1
        (UInt8.ofNat (byteAt z.header 1 / 64 * 64 + code * 16 + byteAt z.header 1 % 16))).length =
        a0.position := by
      simp only [List.length_set]; exact hlen
    have total : a0.position + n - 40 = a0.position - 40 + n := by
      unfold Arrival.Ok at ok0; omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [split, List.take_left' rebuiltLength, hz, total]
      unfold Arrival.Ok at ok0
      exact header_eq (a0.packet.take a0.position) a0.field
        (UInt8.ofNat (fragNext a0.packet a0.position)) (a0.position - 40 + n) code
        (by omega) (by omega)
    · rw [split, List.length_append, rebuiltLength, outn]
    · intro f hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      obtain ⟨headers, headersLength, parts⟩ : ∃ headers : List UInt8,
          headers.length = a0.position ∧ rebuildEcn6 z out code = headers ++ out :=
        ⟨_, rebuiltLength, split⟩
      rw [parts]
      unfold slice
      rw [← headersLength, List.drop_length_add_append]
      apply placed out x.piece.bytes x.piece.start
      intro i inside
      have fin : x.piece.finish ≤ n := (ends x.piece (piece_mem x hx)).1
      simp only [Fragment.finish] at fin
      have lt : x.piece.start + i < out.length := by omega
      obtain ⟨g, hg, gb⟩ := built.2 (x.piece.start + i) out[x.piece.start + i]
        (List.getElem?_eq_getElem lt)
      obtain ⟨low, high, byte⟩ := byteAt_some gb
      simp only [Fragment.finish] at high
      have same : g = x.piece := Classical.byContradiction fun ne =>
        apart_mem held.apart hg (piece_mem x hx) ne
          ⟨by simp only [Fragment.finish]; omega, by simp only [Fragment.finish]; omega,
            by simp only [Fragment.finish]; omega, by simp only [Fragment.finish]; omega⟩
      subst same
      rw [Nat.add_sub_cancel_left] at byte
      rw [List.getElem?_eq_getElem lt]
      exact byte.symm

end Reassembly6
end IpSpec

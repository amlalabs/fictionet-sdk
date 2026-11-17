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
engine step keeps that relation (`transition_tracked`), and `Receive6.keep`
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

/-! ## Receiving a fragment extends what is held by that fragment -/

theorem final_end_some {last : Option Nat} {g : Fragment} {n : Nat}
    (h : FinalEnd last g = some n) :
    (g.more = true ∧ last = some n) ∨ (g.more = false ∧ n = g.finish) := by
  unfold FinalEnd at h
  split at h
  · exact Or.inl ⟨‹_›, h⟩
  · exact Or.inr ⟨by simpa using ‹¬ g.more = true›, (Option.some.inj h).symm⟩

theorem final_end_none {last : Option Nat} {g : Fragment}
    (h : FinalEnd last g = none) : g.more = true ∧ last = none := by
  unfold FinalEnd at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem zero_if_some {cfg : Config} {a : Arrival} {lm : Bool} {z : Zero}
    (h : zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece = some z) :
    fragOffset a.packet a.position = 0 ∧
      z = zero6of cfg a.packet a.limit a.position a.field lm := by
  unfold zeroIf6 at h
  split at h
  · have start : 8 * fragOffset a.packet a.position = 0 := ‹a.piece.start = 0›
    exact ⟨by omega, (Option.some.inj h).symm⟩
  · cases h

/-- The first fragment of a packet starts a reassembly held by that one
arrival. -/
theorem held_start (cfg : Config) (now : Nat) (a : Arrival) (lm : Bool) (ok : a.Ok)
    (time : a.time = now) :
    Held cfg (key6 a.packet a.position)
      (accumulate now none a.piece (zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece))
      [a] where
  pieces := rfl
  ok := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨ok, rfl, Nat.le_of_eq time.symm, by show x.time < now + 60000; omega⟩
  zero := by
    intro z hz
    obtain ⟨offset, same⟩ := zero_if_some (show zeroIf6 cfg a.packet a.limit a.position a.field
      lm a.piece = some z from hz)
    exact ⟨a, List.mem_singleton.mpr rfl, lm, offset, same⟩
  ends := by
    intro n hn
    rcases final_end_some (show FinalEnd none a.piece = some n from hn) with ⟨_, none⟩ | ⟨last, at'⟩
    · cases none
    · subst at'
      refine ⟨fun f hf => ?_, a.piece, List.mem_singleton.mpr rfl, last, rfl⟩
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  open' := by
    intro hn f hf
    obtain rfl := List.mem_singleton.mp hf
    exact (final_end_none (show FinalEnd none a.piece = none from hn)).1
  apart := List.pairwise_singleton _ _

/-- A later fragment that overlaps nothing held and agrees with the known end
extends the reassembly by that one arrival. -/
theorem held_extend {cfg : Config} {r : Reassembly} {got : List Arrival} (now : Nat)
    (a : Arrival) (lm : Bool) (held : Held cfg (key6 a.packet a.position) r got)
    (ok : a.Ok) (time : a.time = now) (early : r.first ≤ now) (late : now < r.first + 60000)
    (separate : ∀ old ∈ r.fragments, ¬ Overlap old a.piece)
    (fits : EndFits r.fragments r.last a.piece) :
    Held cfg (key6 a.packet a.position)
      (accumulate now (some r) a.piece
        (zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece))
      (got ++ [a]) where
  pieces := by
    show r.fragments ++ [a.piece] = (got ++ [a]).map Arrival.piece
    rw [List.map_append, held.pieces]; rfl
  ok := by
    intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact held.ok x old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨ok, rfl, by show r.first ≤ x.time; omega, by show x.time < r.first + 60000; omega⟩
  zero := by
    intro z hz
    cases given : zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece with
    | some z' =>
      have same : z' = z := by
        have hz' : (match zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece with
          | some z => some z | none => r.zero) = some z := hz
        rw [given] at hz'
        exact Option.some.inj hz'
      subst same
      obtain ⟨offset, same⟩ := zero_if_some given
      exact ⟨a, List.mem_append_right _ (List.mem_singleton.mpr rfl), lm, offset, same⟩
    | none =>
      have hz' : (match zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece with
        | some z => some z | none => r.zero) = some z := hz
      rw [given] at hz'
      obtain ⟨x, hx, found⟩ := held.zero z hz'
      exact ⟨x, List.mem_append_left _ hx, found⟩
  ends := by
    intro n hn
    show (∀ f ∈ r.fragments ++ [a.piece], f.finish ≤ n ∧ (f.more = false → f.finish = n)) ∧
      ∃ f ∈ r.fragments ++ [a.piece], f.more = false ∧ f.finish = n
    rcases final_end_some (show FinalEnd r.last a.piece = some n from hn) with
      ⟨more, known⟩ | ⟨last, at'⟩
    · obtain ⟨all, f, hf, final⟩ := held.ends n known
      refine ⟨fun g hg => ?_, f, List.mem_append_left _ hf, final⟩
      rcases List.mem_append.mp hg with old | new
      · exact all g old
      · obtain rfl := List.mem_singleton.mp new
        exact fits.1 n known
    · subst at'
      refine ⟨fun g hg => ?_, a.piece, List.mem_append_right _ (List.mem_singleton.mpr rfl),
        last, rfl⟩
      rcases List.mem_append.mp hg with old | new
      · refine ⟨fits.2 last g old, fun final => ?_⟩
        cases known : r.last with
        | none => exact absurd (held.open' known g old) (by simp [final])
        | some m =>
          have here := (fits.1 m known).2 last
          have there := ((held.ends m known).1 g old).2 final
          omega
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨Nat.le_refl _, fun _ => rfl⟩
  open' := by
    intro hn f hf
    obtain ⟨more, known⟩ := final_end_none (show FinalEnd r.last a.piece = none from hn)
    rcases List.mem_append.mp (show f ∈ r.fragments ++ [a.piece] from hf) with old | new
    · exact held.open' known f old
    · obtain rfl := List.mem_singleton.mp new
      exact more
  apart := by
    show (r.fragments ++ [a.piece]).Pairwise (fun a b => ¬ Overlap a b)
    rw [List.pairwise_append]
    refine ⟨held.apart, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    obtain rfl := List.mem_singleton.mp hy
    exact separate x hx

/-- Every reassembly of an IPv6 packet that the engine holds and has not
abandoned was built from some list of arrivals. -/
def Tracked (cfg : Config) (s : Machine) : Prop :=
  ∀ e ∈ s.slots, ∀ src dst id, e.1 = Key.v6 src dst id → e.2.abandoned = false →
    ∃ got, Held cfg e.1 e.2 got

/-- RFC 8200 4.5: the engine's step for a fragment it keeps (`Receive6.keep`,
and `Receive6.finish` before it completes) takes what was held for that packet,
built from the arrivals `got`, to a reassembly built from `got` followed by
exactly the packet just received. -/
theorem held_step {cfg : Config} {s : Machine} (tracked : Tracked cfg s) (fresh : Fresh cfg s)
    (a : Arrival) (lm : Bool) (ok : a.Ok) (time : a.time = s.now)
    (clean : ∀ r, s.lookup (key6 a.packet a.position) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ Overlap old a.piece) ∧ EndFits r.fragments r.last a.piece) :
    ∃ got,
      (∀ r, s.lookup (key6 a.packet a.position) = some r →
        Held cfg (key6 a.packet a.position) r got) ∧
      (s.lookup (key6 a.packet a.position) = none → got = []) ∧
      Held cfg (key6 a.packet a.position)
        (accumulate s.now (s.lookup (key6 a.packet a.position)) a.piece
          (zeroIf6 cfg a.packet a.limit a.position a.field lm a.piece))
        (got ++ [a]) := by
  cases found : s.lookup (key6 a.packet a.position) with
  | none =>
    exact ⟨[], fun r h => (by cases h), fun _ => rfl, held_start cfg s.now a lm ok time⟩
  | some r =>
    obtain ⟨live, separate, fits⟩ := clean r found
    obtain ⟨⟨k0, r0⟩, member, hk, hr⟩ := lookup_mem found
    simp only at hk hr
    subst hk hr
    obtain ⟨got, held⟩ := tracked _ member _ _ _ rfl live
    have age := fresh _ member
    have limit : timeout cfg (key6 a.packet a.position) = 60000 := rfl
    simp only [limit] at age
    exact ⟨got, fun r' h => (by cases h; exact held), fun h => (by cases h),
      held_extend s.now a lm held ok time age.1 age.2 separate fits⟩

/-! ## Every step keeps the relation -/

theorem rebuild_length (z : Zero) (out : List UInt8) :
    (rebuild z out).length = z.header.length + out.length := by
  simp only [rebuild, List.length_set, List.length_append]

theorem rebuildEcn6_length (z : Zero) (out : List UInt8) (code : Nat) :
    (rebuildEcn6 z out code).length = z.header.length + out.length := by
  simp only [rebuildEcn6, List.length_set, rebuild_length]

/-- Where the header walk finds a Fragment header: at or after the start, with
its 8 octets inside the packet, named by a Next Header octet before it. -/
theorem walk_fragment (cfg : Config) (p : List UInt8) (limit : Nat) (mc : Bool) {fp f : Nat} :
    ∀ (fuel nh position field : Nat) (first : Bool), field < position →
      walk cfg p limit mc fuel nh position field first = .fragment fp f →
      position ≤ fp ∧ f < fp ∧ fp + 8 ≤ limit := by
  intro fuel
  induction fuel with
  | zero =>
    intro nh position field first _ h
    simp only [walk] at h
    cases h
  | succ fuel ih =>
    intro nh position field first fld h
    simp only [walk] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (injection h with h1 h2; subst h1 h2; exact ⟨Nat.le_refl _, fld, by omega⟩)
      | (obtain ⟨a, b, c⟩ := ih _ _ _ _ (by omega) h; exact ⟨by omega, b, c⟩)

theorem tracked_of_slots {cfg : Config} {s s' : Machine} (h : s'.slots = s.slots)
    (t : Tracked cfg s) : Tracked cfg s' := by
  intro e he
  rw [h] at he
  exact t e he

theorem tracked_put_none {cfg : Config} {s : Machine} (k : Key) (t : Tracked cfg s) :
    Tracked cfg (s.put k none) := by
  intro e he
  simp only [Machine.put, List.append_nil, List.mem_filter] at he
  exact t e he.1

theorem tracked_put_some {cfg : Config} {s : Machine} (k : Key) (r : Reassembly)
    (t : Tracked cfg s)
    (new : ∀ src dst id, k = Key.v6 src dst id → r.abandoned = false → ∃ got, Held cfg k r got) :
    Tracked cfg (s.put k (some r)) := by
  intro e he
  simp only [Machine.put, List.mem_append, List.mem_filter, List.mem_singleton] at he
  rcases he with ⟨he, _⟩ | rfl
  · exact t e he
  · exact new

theorem dispatch6_slots {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    s'.slots = s.slots := by
  cases d <;> rfl

/-- Receiving an IPv6 packet keeps every held reassembly built from arrivals. -/
theorem receive6_tracked {cfg : Config} (valid : cfg.Valid) {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s')
    (tracked : Tracked cfg s) (fresh : Fresh cfg s) (pos : 40 ≤ position)
    (fld : field < position) (lim : limit ≤ p.length) : Tracked cfg s' := by
  induction h with
  | upper _ _ _ _ _ _ _ _ _ _ _ _ _ dispatch => exact tracked_of_slots (dispatch6_slots dispatch) tracked
  | noNext => exact tracked
  | discard => exact tracked
  | problem => exact tracked_of_slots (by simp) tracked
  | unaligned => exact tracked_of_slots (by simp) tracked
  | tooLong => exact tracked_of_slots (by simp) tracked
  | headless => exact tracked_of_slots (by simp) tracked
  | atomic s s' p limit nh position field first lm fragmented fp f walked whole rest ih =>
    obtain ⟨after, before, inside⟩ := walk_fragment cfg p limit _ _ _ _ _ _ fld walked
    refine ih tracked fresh (by omega) before ?_
    rw [rebuild_length]
    simp only [zero6of, List.length_set, List.length_take, slice, List.length_drop]
    omega
  | oversizeDrop => exact tracked
  | oversizeRemove => exact tracked_put_none _ tracked
  | full => exact tracked
  | abandoned => exact tracked
  | overlap =>
    exact tracked_put_some _ _ tracked (fun _ _ _ _ live => by cases live)
  | duplicate => exact tracked
  | inconsistentDrop => exact tracked
  | inconsistentRemove => exact tracked_put_none _ tracked
  | keep s p limit nh position field first lm fragmented fp f walked queueable fits room clean
      incomplete =>
    obtain ⟨after, before, inside⟩ := walk_fragment cfg p limit _ _ _ _ _ _ fld walked
    obtain ⟨got, _, _, held⟩ := held_step tracked fresh ⟨s.now, p, limit, fp, f⟩ lm
      ⟨(by omega : 40 ≤ fp), before, inside, lim⟩ rfl clean
    exact tracked_put_some _ _ tracked (fun _ _ _ _ _ => ⟨_, held⟩)
  | ecnConflict => exact tracked_put_none _ tracked
  | finish s s' p limit nh position field first lm fragmented fp f n z out code walked queueable
      fits room clean done sized reassembled ecn rest ih =>
    obtain ⟨after, before, inside⟩ := walk_fragment cfg p limit _ _ _ _ _ _ fld walked
    obtain ⟨got, _, _, held⟩ := held_step tracked fresh ⟨s.now, p, limit, fp, f⟩ lm
      ⟨(by omega : 40 ≤ fp), before, inside, lim⟩ rfl clean
    obtain ⟨a0, m0, lm0, _, zeq⟩ := held.zero z done.2.2
    have ok0 := (held.ok a0 m0).1
    unfold Arrival.Ok at ok0
    have header : z.header.length = a0.position := by
      rw [zeq]; simp only [zero6of, List.length_set, List.length_take]; omega
    have named : z.nextHeaderField = a0.field := by rw [zeq]; rfl
    refine ih (tracked_put_none _ tracked)
      (fresh_of_keeps valid fresh (keeps_put_none _ _)) (by omega) (by omega) ?_
    rw [rebuildEcn6_length, reassembled.1]
  | finishTooLong => exact tracked_put_none _ tracked

theorem dispatch4_slots {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : s'.slots = s.slots := by
  cases d <;> first | rfl | simp

/-- Receiving an IPv4 datagram touches only IPv4 reassemblies. -/
theorem receive4_tracked {cfg : Config} {s s' : Machine} {p : List UInt8} {b : Bool}
    (h : Receive4 cfg s p b s') (t : Tracked cfg s) : Tracked cfg s' := by
  cases h with
  | malformed => exact t
  | misaddressed => exact t
  | badOption => exact tracked_of_slots (by simp) t
  | sourceRouteFailed => exact tracked_of_slots (by simp) t
  | whole =>
    rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
    · subst h1; exact tracked_of_slots (dispatch4_slots (by assumption)) t
    · subst h1
      exact tracked_of_slots (dispatch4_slots (by assumption)) (tracked_put_none _ t)
  | full => exact t
  | irregularDrop => exact t
  | irregularAbandon => exact tracked_put_none _ t
  | keep =>
    exact tracked_put_some _ _ t (fun _ _ _ key _ => by unfold key4 at key; cases key)
  | ecnConflict => exact tracked_put_none _ t
  | finish =>
    rename_i dispatch
    exact tracked_of_slots (dispatch4_slots dispatch) (tracked_put_none _ t)
  | finishOversize => exact tracked_put_none _ t

theorem icmpDrain_slots {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s') :
    s'.slots = s.slots := by
  induction h with
  | done => rfl
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

/-- Every step of the engine keeps every held IPv6 reassembly built from the
arrivals received for it. -/
theorem transition_tracked {cfg : Config} (valid : cfg.Valid) {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (t : Tracked cfg s) (fresh : Fresh cfg s) : Tracked cfg s' := by
  cases h with
  | packet4 =>
    rename_i r handled
    exact tracked_of_slots (icmpDrain_slots handled) (receive4_tracked r t)
  | packet6 =>
    rename_i ok addressed r handled
    exact tracked_of_slots (icmpDrain_slots handled)
      (receive6_tracked valid r t fresh (Nat.le_refl 40) (by omega) ok.2.2)
  | tick =>
    rename_i later handled
    refine tracked_of_slots (icmpDrain_slots handled) ?_
    intro e he
    simp only [Machine.tick, List.mem_filter] at he
    exact t e he.1
  | tickFull =>
    intro e he
    simp only [Machine.expire, List.mem_filter] at he
    exact t e he.1
  | portUnreachable4 =>
    rename_i handled
    exact tracked_of_slots (icmpDrain_slots handled)
      (tracked_of_slots (by simp [Machine.forgetDelivery]) t)
  | portUnreachable6 =>
    rename_i handled
    exact tracked_of_slots (icmpDrain_slots handled)
      (tracked_of_slots (by simp [Machine.forgetDelivery]) t)
  | _ => exact t

/-- From the initial state, through every run of the engine, every IPv6
reassembly it holds was built from arrivals, and none has outlived its
deadline. -/
theorem run_tracked {cfg : Config} {s s' : Machine} (initial : Initial cfg s)
    (run : Run cfg s s') : Tracked cfg s' ∧ Fresh cfg s' := by
  induction run with
  | refl =>
    have empty : s.slots = [] := initial.2.1
    constructor
    · intro e he; rw [empty] at he; cases he
    · intro e he; rw [empty] at he; cases he
  | step m first next ih =>
    exact ⟨transition_tracked initial.1 next ih.1 ih.2, transition_fresh initial.1 next ih.2⟩

/-! ## The completed packet is the protocol's reassembly -/

/-- RFC 8200 4.5 and RFC 3168 5.3, at the engine's own completion rule. Under
the premises of `Receive6.finish`, in a state whose held reassemblies were
built from arrivals: what was held for this packet was built from some
arrivals `got`, and the packet the engine goes on to process
(`rebuildEcn6 z out code`) is the protocol spec's `Ipv6Reassembly` of `got`
followed by the fragment just received. -/
theorem finish_reassembly {cfg : Config} {s : Machine} {p : List UInt8}
    {limit nh position field fp f n code : Nat} {first lm : Bool} {z : Zero} {out : List UInt8}
    (tracked : Tracked cfg s) (fresh : Fresh cfg s) (pos : 40 ≤ position)
    (fld : field < position) (lim : limit ≤ p.length)
    (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
    (clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
      EndFits r.fragments r.last (piece6 p limit fp))
    (done : Finished (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
      (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z)
    (sized : z.header.length - 40 + n ≤ 65535 ∧ z.header.length + n ≤ cfg.emtu6)
    (reassembled : Reassembles (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
      (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments n out)
    (ecn : ReassemblyEcn (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
      (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments code) :
    ∃ got : List Arrival,
      (∀ r, s.lookup (key6 p fp) = some r → Held cfg (key6 p fp) r got) ∧
      (s.lookup (key6 p fp) = none → got = []) ∧
      ((∀ a ∈ got ++ [(⟨s.now, p, limit, fp, f⟩ : Arrival)], a.piece.bytes ≠ []) →
        ∀ dropDuplicates, Ipv6Reassembly dropDuplicates
          ((got ++ [(⟨s.now, p, limit, fp, f⟩ : Arrival)]).map Arrival.fragment)
          (rebuildEcn6 z out code)) := by
  obtain ⟨after, before, inside⟩ := walk_fragment cfg p limit _ _ _ _ _ _ fld walked
  obtain ⟨got, prior, fresh', held⟩ := held_step tracked fresh ⟨s.now, p, limit, fp, f⟩ lm
    ⟨(by omega : 40 ≤ fp), before, inside, lim⟩ rfl clean
  exact ⟨got, prior, fresh', fun solid dropDuplicates =>
    held_reassembly held done sized.1 reassembled ecn solid dropDuplicates⟩

/-! ## Abandoned reassemblies and their reports -/

/-- RFC 8200 4.5: when the 60 seconds run out, the Time Exceeded the engine
queues quotes an offset-zero fragment received for that packet, as the
protocol spec's `Ipv6ReassemblyReport` requires of a timeout report. -/
theorem timeout_report {cfg : Config} {k : Key} {r : Reassembly} {got : List Arrival}
    (held : Held cfg k r got) {report : Report} (h : expiryReport (k, r) = some report) :
    ∃ a ∈ got, report.invoking = a.packet.take a.limit ∧
      Ipv6ReassemblyReport (got.map Arrival.fragment) .timeout (some a.fragment) := by
  unfold expiryReport at h
  dsimp only at h
  split at h
  · cases h
  · cases hz : r.zero with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h
      dsimp only at h
      split at h
      · obtain ⟨a, ha, lm, offset, zeq⟩ := held.zero z hz
        have quoted : report.invoking = z.invoking := by
          rw [← Option.some.inj h]; cases k <;> rfl
        exact ⟨a, ha, by rw [quoted, zeq]; rfl, List.mem_map_of_mem ha, offset⟩
      · cases h

/-- RFC 8200 4.5 and RFC 5722 4: an overlap abandons the packet "and no ICMP
error messages should be sent". The engine's overlap step queues no error, and
the abandoned entry never yields a timeout report, which is the protocol
spec's `Ipv6ReassemblyReport` for an overlap with no report. -/
theorem overlap_report (s : Machine) (k : Key) (r : Reassembly) (x : List UInt8)
    (fs : List Ipv6Fragment) :
    ((s.put k (some (abandon r))).drop .overlap x).errors = s.errors ∧
    (∀ e ∈ ((s.put k (some (abandon r))).drop .overlap x).slots, e.1 = k →
      expiryReport e = none) ∧
    Ipv6ReassemblyReport fs .overlap none := by
  refine ⟨rfl, ?_, trivial⟩
  intro e he hk
  simp only [Machine.drop, Machine.put, List.mem_append, List.mem_filter, List.mem_singleton,
    bne_iff_ne, ne_eq] at he
  rcases he with ⟨_, ne⟩ | rfl
  · exact absurd hk ne
  · rfl

/-! ## A complete packet of at most 1500 octets is not refused for size -/

theorem complete_reassembles {fragments : List Fragment} :
    ∀ n, (∀ position, position < n →
      ∃ f ∈ fragments, f.start ≤ position ∧ position < f.finish) →
    ∃ out, Reassembles fragments n out := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨[], rfl, fun position byte h => by simp at h⟩
  | succ n ih =>
    intro cover
    obtain ⟨out, len, source⟩ := ih (fun position h => cover position (by omega))
    obtain ⟨f, hf, low, high⟩ := cover n (by omega)
    simp only [Fragment.finish] at high
    have inside : n - f.start < f.bytes.length := by omega
    refine ⟨out ++ [f.bytes[n - f.start]], by simp [len], ?_⟩
    intro position byte h
    by_cases lt : position < n
    · rw [List.getElem?_append_left (by omega)] at h
      exact source position byte h
    · have bound := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append, List.length_singleton, len] at bound
      have here : position = n := by omega
      subst here
      rw [List.getElem?_append_right (by omega), len, Nat.sub_self] at h
      have same : f.bytes[position - f.start] = byte := by simpa using h
      refine ⟨f, hf, ?_⟩
      simp only [Fragment.byteAt, low, ↓reduceIte]
      rw [List.getElem?_eq_getElem inside, same]

/-- RFC 8200 5: "A node must be able to accept a fragmented packet that, after
reassembly, is as large as 1500 octets." When what the engine holds is
complete and the packet is at most 1500 octets: the size premises of
`Receive6.finish` hold, so `Receive6.finishTooLong` cannot apply; every
fragment of it passed `Fits6`, so `Receive6.oversizeDrop` and
`Receive6.oversizeRemove` could not apply to any; the reassembled data
exists; and unless CE and Not-ECT are mixed (RFC 3168 5.3) a combined ECN
codepoint exists, so `Receive6.ecnConflict` cannot apply. -/
theorem complete_not_refused {cfg : Config} (valid : cfg.Valid) {k : Key} {r : Reassembly}
    {got : List Arrival} (held : Held cfg k r got) {n : Nat} {z : Zero}
    (done : Finished r n z) (small : z.header.length + n ≤ 1500) :
    (z.header.length - 40 + n ≤ 65535 ∧ z.header.length + n ≤ cfg.emtu6) ∧
    (∀ a ∈ got, Fits6 cfg a.packet a.limit a.position) ∧
    (∃ out, Reassembles r.fragments n out) ∧
    (¬ (0 ∈ r.fragments.map Fragment.ecn ∧ 3 ∈ r.fragments.map Fragment.ecn) →
      ∃ code, ReassemblyEcn r.fragments code) := by
  obtain ⟨last, complete, zero⟩ := done
  obtain ⟨a0, m0, lm, _, zeq⟩ := held.zero z zero
  have ok0 := (held.ok a0 m0).1
  unfold Arrival.Ok at ok0
  have header : z.header.length = a0.position := by
    rw [zeq]; simp only [zero6of, List.length_set, List.length_take]; omega
  have large := valid.emtu6.1
  obtain ⟨n', hn', covered⟩ := complete
  have same : n' = n := Option.some.inj (hn'.symm.trans last)
  subst same
  refine ⟨⟨by omega, by omega⟩, ?_, complete_reassembles n' covered, ?_⟩
  · intro a ha
    have fin : a.piece.finish ≤ n' :=
      ((held.ends n' last).1 a.piece (by rw [held.pieces]; exact List.mem_map_of_mem ha)).1
    show 40 + a.piece.finish ≤ cfg.emtu6
    omega
  · intro compatible
    refine reassemblyEcn_available r.fragments ?_ compatible
    intro f hf
    rw [held.pieces] at hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    show byteAt a.packet 1 / 16 % 4 < 4
    omega

/-! ## Where the engine and the protocol spec differ: empty fragments

The engine's `Overlap` counts shared octets, so a fragment with no data
overlaps nothing. The protocol spec's `Ipv6Overlap` compares ranges, so a
fragment with no data whose offset lies strictly inside another fragment
overlaps it. The engine keeps both fragments below; the protocol spec's
`Ipv6Reassembly` refuses any set that holds them. `held_reassembly` and
`finish_reassembly` therefore ask that no received fragment was empty. -/

def outerArrival : Arrival :=
  ⟨0, List.replicate 40 0 ++ [59, 0, 0, 1, 0, 0, 0, 1] ++ List.replicate 16 7, 64, 40, 6⟩

def emptyArrival : Arrival :=
  ⟨0, List.replicate 40 0 ++ [59, 0, 0, 9, 0, 0, 0, 1], 48, 40, 6⟩

theorem empty_fragment_differs :
    outerArrival.Ok ∧ emptyArrival.Ok ∧
    key6 outerArrival.packet outerArrival.position =
      key6 emptyArrival.packet emptyArrival.position ∧
    Aligned outerArrival.piece ∧ Aligned emptyArrival.piece ∧
    emptyArrival.piece.bytes = [] ∧
    ¬ Overlap outerArrival.piece emptyArrival.piece ∧
    ∀ dropDuplicates, Ipv6Overlap dropDuplicates outerArrival.fragment emptyArrival.fragment := by
  refine ⟨by unfold Arrival.Ok; decide +kernel, by unfold Arrival.Ok; decide +kernel,
    by decide +kernel, by unfold Aligned; decide +kernel, by unfold Aligned; decide +kernel,
    by decide +kernel, by unfold Overlap; decide +kernel, fun dropDuplicates => ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, fun h => absurd h.2 (by decide +kernel)⟩

#print axioms held_reassembly
#print axioms held_step
#print axioms receive6_tracked
#print axioms transition_tracked
#print axioms run_tracked
#print axioms finish_reassembly
#print axioms timeout_report
#print axioms overlap_report
#print axioms complete_not_refused
#print axioms empty_fragment_differs

end Reassembly6
end IpSpec

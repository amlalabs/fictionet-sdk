import IpRustSendFragments6
import IpFragmentPlan4

/-! # The fragments RFC 8200 4.5's plan cuts are the ones `Fragments6` admits

`fragment6Packet` is one fragment of a send in fragments, octet by octet:
the IPv6 header (version 6, the Traffic Class, Flow Label 0, the Payload
Length, Next Header 44 or the request's protocol, the Hop Limit and the two
addresses), the request's Per-Fragment headers with the last one's Next
Header changed to 44, the Fragment header (the Next Header those headers
named, the offset and the M flag, the Identification), then the fragment's
octets of what follows the Per-Fragment headers. `planned_fragments6`: the
packets of `fragmentPlan6`'s pieces are fragments `Fragments6` admits and
`Planned6` names, for a request the host can fragment (`Fragmentable6`)
under an Identification no live row holds. The Rust frames
`fragment_frame6` writes are these packets (`IpRustTransmitFragments6`). -/

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes)

namespace IpSpec

/-- The pieces `fragmentPlan6` cuts: starts, ends and count. -/
def plan6Room (emtu headers : Nat) : Nat := emtu - 48 - headers
def plan6Chunk (emtu headers : Nat) : Nat := plan6Room emtu headers / 8 * 8
def plan6Count (emtu headers length : Nat) : Nat :=
  if length ≤ plan6Room emtu headers then 1
  else 1 + (length - plan6Room emtu headers + (plan6Chunk emtu headers - 1)) /
    plan6Chunk emtu headers
def plan6Start (emtu headers j : Nat) : Nat := j * plan6Chunk emtu headers
def plan6End (emtu headers length j : Nat) : Nat :=
  if j + 1 = plan6Count emtu headers length then length else (j + 1) * plan6Chunk emtu headers

theorem fragmentPlan6_eq (emtu headers length : Nat) :
    fragmentPlan6 emtu headers length =
      (List.range (plan6Count emtu headers length)).map
        (fun j => (plan6Start emtu headers j, plan6End emtu headers length j)) := rfl

/-- What every piece of the plan is: inside the octets, non-empty, at most
the room after the headers, at a multiple of eight; a piece that is not the
last ends at the next one's start, before the end, with a multiple of eight
octets; the last ends at the end. -/
theorem plan6_facts {E k L : Nat} (c8 : 8 ≤ plan6Chunk E k) (pos : 0 < L) {j : Nat}
    (hj : j < plan6Count E k L) :
    plan6Start E k j < plan6End E k L j ∧ plan6End E k L j ≤ L ∧
      plan6End E k L j - plan6Start E k j ≤ plan6Room E k ∧ plan6Start E k j % 8 = 0 ∧
      (j + 1 < plan6Count E k L → plan6End E k L j = plan6Start E k (j + 1) ∧
        plan6End E k L j < L ∧ (plan6End E k L j - plan6Start E k j) % 8 = 0) ∧
      (j + 1 = plan6Count E k L → plan6End E k L j = L) := by
  have CR : plan6Chunk E k ≤ plan6Room E k := Nat.div_mul_le_self _ 8
  have C8 : plan6Chunk E k % 8 = 0 := Nat.mul_mod_left _ _
  have st8 : j * plan6Chunk E k % 8 = 0 := by rw [Nat.mul_mod, C8]; simp
  generalize hR : plan6Room E k = R at *
  generalize hC : plan6Chunk E k = C at *
  have hS : plan6Start E k j = j * C := by unfold plan6Start; rw [hC]
  have hS1 : plan6Start E k (j + 1) = (j + 1) * C := by unfold plan6Start; rw [hC]
  rw [hS, hS1]
  by_cases one : L ≤ R
  · have c1 : plan6Count E k L = 1 := by unfold plan6Count; rw [hR]; exact IpRust.ite_yes one
    rw [c1] at hj ⊢
    have j0 : j = 0 := by omega
    subst j0
    have e0 : plan6End E k L 0 = L := by unfold plan6End; rw [c1]; exact IpRust.ite_yes rfl
    rw [e0, Nat.zero_mul]
    exact ⟨pos, le_refl _, by omega, by simp, fun h => absurd h (by omega), fun _ => rfl⟩
  generalize hq : (L - R + (C - 1)) / C = q
  have cq : plan6Count E k L = 1 + q := by
    unfold plan6Count; rw [hR, hC, IpRust.ite_no one, hq]
  have qC : q * C ≤ L - R + (C - 1) := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have qC' : L - R + (C - 1) < q * C + C := by rw [← hq]; exact Nat.lt_div_mul_add (by omega)
  rw [cq] at hj ⊢
  have jq : j ≤ q := by omega
  have jC : j * C ≤ q * C := Nat.mul_le_mul_right C jq
  by_cases last : j + 1 = 1 + q
  · have eL : plan6End E k L j = L := by
      unfold plan6End; rw [cq]; exact IpRust.ite_yes last
    have jv : j = q := by omega
    subst jv
    rw [eL]
    exact ⟨by omega, le_refl _, by omega, st8, fun h => absurd h (by omega), fun _ => rfl⟩
  · have eM : plan6End E k L j = (j + 1) * C := by
      unfold plan6End; rw [cq, hC]; exact IpRust.ite_no last
    have j1 : (j + 1) * C ≤ q * C := Nat.mul_le_mul_right C (by omega)
    have e1 : (j + 1) * C = j * C + C := Nat.succ_mul j C
    rw [eM]
    refine ⟨by omega, by omega, by omega, st8, fun _ => ⟨rfl, by omega, ?_⟩,
      fun h => absurd h last⟩
    rw [e1, Nat.add_sub_cancel_left]; exact C8

/-- Earlier pieces end at or before later ones start. -/
theorem plan6_ordered {E k L i j : Nat} (ij : i < j) (hj : j < plan6Count E k L) :
    plan6End E k L i ≤ plan6Start E k j := by
  unfold plan6End plan6Start
  rw [IpRust.ite_no (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Every octet lies in some piece. -/
theorem plan6_covers {E k L : Nat} (c8 : 8 ≤ plan6Chunk E k) {x : Nat}
    (hx : x < L) :
    ∃ j, j < plan6Count E k L ∧ plan6Start E k j ≤ x ∧ x < plan6End E k L j := by
  have cpos : 0 < plan6Count E k L := by unfold plan6Count; split <;> simp
  generalize hC : plan6Chunk E k = C at *
  have lo : x / C * C ≤ x := Nat.div_mul_le_self x C
  have hi : x < (x / C + 1) * C := by
    rw [Nat.succ_mul]; exact Nat.lt_div_mul_add (by omega)
  by_cases inner : x / C + 1 < plan6Count E k L
  · refine ⟨x / C, by omega, ?_, ?_⟩
    · unfold plan6Start; rw [hC]; exact lo
    · unfold plan6End; rw [IpRust.ite_no (by omega), hC]; exact hi
  · refine ⟨plan6Count E k L - 1, by omega, ?_, ?_⟩
    · unfold plan6Start; rw [hC]
      exact le_trans (Nat.mul_le_mul_right C (by omega)) lo
    · unfold plan6End; rw [IpRust.ite_yes (by omega)]; exact hx

end IpSpec

namespace IpRust

open IpSpec
open IpSpec.Interface (byteAt_append_left byteAt_append_right be16_eq)

/-- Fragment `j` of a send in fragments, octet by octet (RFC 8200 4.5): the
IPv6 header, the `k` octets of Per-Fragment headers with the Next Header at
`f` changed to 44, the Fragment header with Identification `id`, the offset
`st` and the M flag `more`, then the octets from `st` to `en` of what
follows the Per-Fragment headers. -/
def fragment6Packet (req : Send) (hop k f id st en : Nat) (more : Bool) : List UInt8 :=
  [UInt8.ofNat (96 + req.tos / 16), UInt8.ofNat (req.tos % 16 * 16), 0, 0,
    UInt8.ofNat ((k + 8 + (en - st)) / 256 % 256), UInt8.ofNat ((k + 8 + (en - st)) % 256),
    UInt8.ofNat (if k = 0 then 44 else req.protocol), UInt8.ofNat hop] ++
  req.source ++ req.destination ++ (req.payload.take k).set f 44 ++
  ([UInt8.ofNat (if k = 0 then req.protocol else byteAt req.payload f), 0,
    UInt8.ofNat ((st + if more then 1 else 0) / 256 % 256),
    UInt8.ofNat ((st + if more then 1 else 0) % 256)] ++ natBytes 4 id) ++
  slice req.payload (k + st) (en - st)

/-- The packets of the plan's pieces. -/
def planned6Packets (cfg : Config) (m : Machine) (req : Send) (k f id : Nat) :
    List (List UInt8) :=
  let E := emtuS6 cfg m req.source req.destination
  let L := req.payload.length - k
  (List.range (plan6Count E k L)).map (fun j =>
    fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id (plan6Start E k j)
      (plan6End E k L j) (decide (j + 1 < plan6Count E k L)))

theorem natBytes4_length (x : Nat) : (natBytes 4 x).length = 4 := by
  simp [natBytes]

theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

theorem be32_append_right (a b : List UInt8) (i : Nat) :
    be32 (a ++ b) (a.length + i) = be32 b i := by
  simp only [be32, FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.foldl_cons, List.foldl_nil, Nat.add_assoc]
  simp only [IpSpec.Interface.byteAt_append_right _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem be32_natBytes4 (r : List UInt8) (x : Nat) : be32 (natBytes 4 x ++ r) 0 = x % 2 ^ 32 := by
  simp only [be32, FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.foldl, byteAt, natBytes, List.map, List.cons_append, Nat.zero_add,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    u8_ofNat_toNat]
  omega

theorem byteAt_ofNat_lt (l : List UInt8) (i v : Nat) (h : l[i]? = some (UInt8.ofNat v))
    (small : v < 256) : byteAt l i = v := by
  simp only [byteAt, h, Option.map_some, Option.getD_some, u8_ofNat_toNat]
  omega

/-- The octets of one planned packet, read where `Fragments6` reads them. -/
theorem fragment6Packet_facts (req : Send) (hop k f id st en : Nat) (more : Bool)
    (lsrc : req.source.length = 16) (ldst : req.destination.length = 16)
    (htos : req.tos < 256) (hproto : req.protocol < 256) (hhop : hop < 256)
    (hk : k ≤ req.payload.length) (hen : k + en ≤ req.payload.length) (lt : st < en)
    (st8 : st % 8 = 0) (hid : id < 2 ^ 32) (small : k + 8 + (en - st) < 65536)
    (hL : req.payload.length ≤ 65535) :
    let p := fragment6Packet req hop k f id st en more
    p.length = 48 + k + (en - st) ∧
    byteAt p 0 = 96 + req.tos / 16 ∧ byteAt p 1 = req.tos % 16 * 16 ∧
    byteAt p 2 = 0 ∧ byteAt p 3 = 0 ∧
    source6 p = req.source ∧ destination6 p = req.destination ∧
    byteAt p 6 = (if k = 0 then 44 else req.protocol) ∧ byteAt p 7 = hop ∧
    slice p 40 k = (req.payload.take k).set f 44 ∧
    be16 p 4 = k + 8 + (en - st) ∧
    fragNext p (40 + k) = (if k = 0 then req.protocol else byteAt req.payload f) ∧
    byteAt p (41 + k) = 0 ∧ be16 p (42 + k) = st + (if more then 1 else 0) ∧
    fragId p (40 + k) = id ∧
    p.drop (48 + k) = slice req.payload (k + st) (en - st) := by
  intro p
  have lX : ((req.payload.take k).set f 44).length = k := by simp; omega
  have lD : (slice req.payload (k + st) (en - st)).length = en - st := by
    simp [slice]; omega
  let A : List UInt8 := [UInt8.ofNat (96 + req.tos / 16), UInt8.ofNat (req.tos % 16 * 16), 0, 0,
    UInt8.ofNat ((k + 8 + (en - st)) / 256 % 256), UInt8.ofNat ((k + 8 + (en - st)) % 256),
    UInt8.ofNat (if k = 0 then 44 else req.protocol), UInt8.ofNat hop]
  let X := (req.payload.take k).set f 44
  let G : List UInt8 := [UInt8.ofNat (if k = 0 then req.protocol else byteAt req.payload f), 0,
    UInt8.ofNat ((st + if more then 1 else 0) / 256 % 256),
    UInt8.ofNat ((st + if more then 1 else 0) % 256)] ++ natBytes 4 id
  let D := slice req.payload (k + st) (en - st)
  have hp : p = A ++ req.source ++ req.destination ++ X ++ G ++ D := rfl
  have lX : X.length = k := lX
  have lD : D.length = en - st := lD
  have lA : A.length = 8 := rfl
  have lG : G.length = 8 := by simp [G, natBytes4_length]
  have l40 : (A ++ req.source ++ req.destination).length = 40 := by simp [lA, lsrc, ldst]
  have lead : ∀ i, i < 8 → byteAt p i = byteAt A i := by
    intro i hi
    rw [hp, byteAt_append_left _ _ _ (by simp [lA, lsrc, ldst, lX, lG]; omega),
      byteAt_append_left _ _ _ (by simp [lA, lsrc, ldst, lX]; omega),
      byteAt_append_left _ _ _ (by simp [lA, lsrc, ldst]; omega),
      byteAt_append_left _ _ _ (by simp [lA, lsrc]; omega),
      byteAt_append_left _ _ _ (by simp [lA]; omega)]
  have frag : ∀ i, i < 8 → byteAt p (40 + k + i) = byteAt G i := by
    intro i hi
    rw [hp, byteAt_append_left _ _ _ (by simp [lA, lsrc, ldst, lX, lG]; omega),
      byteAt_append_right _ _ _ (by simp [lA, lsrc, ldst, lX]; omega)]
    congr 1
    simp [lA, lsrc, ldst, lX]; omega
  have pnat : ∀ v : Nat, v < 256 → (UInt8.ofNat v).toNat = v := by
    intro v hv; simp only [u8_ofNat_toNat]; omega
  have offSmall : st + (if more then 1 else 0) < 65536 := by split <;> omega
  have plenA : be16 p 4 = k + 8 + (en - st) := by
    rw [be16_eq, lead 4 (by omega), lead 5 (by omega)]
    simp only [A, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [pnat _ (by omega), pnat _ (by omega)]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, plenA, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; simp only [List.length_append, lA, lsrc, ldst, lX, lG, lD]; omega
  · rw [lead 0 (by omega)]; simp only [A, byteAt, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]; rw [pnat _ (by omega)]
  · rw [lead 1 (by omega)]
    simp only [A, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [pnat _ (by omega)]
  · rw [lead 2 (by omega)]; rfl
  · rw [lead 3 (by omega)]; rfl
  · unfold source6
    have e : p = A ++ req.source ++ (req.destination ++ X ++ G ++ D) := by
      rw [hp]; simp only [List.append_assoc]
    rw [e]; exact slice_mid A req.source _ 8 16 lA lsrc
  · unfold destination6
    have e : p = A ++ req.source ++ req.destination ++ (X ++ G ++ D) := by
      rw [hp]; simp only [List.append_assoc]
    rw [e]; exact slice_mid (A ++ req.source) req.destination _ 24 16 (by simp [lA, lsrc]) ldst
  · rw [lead 6 (by omega)]
    simp only [A, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [pnat _ (by split <;> omega)]
  · rw [lead 7 (by omega)]
    simp only [A, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [pnat _ hhop]
  · have e : p = A ++ req.source ++ req.destination ++ X ++ (G ++ D) := by
      rw [hp]; simp only [List.append_assoc]
    rw [e]; exact slice_mid _ X _ 40 k l40 lX
  · unfold fragNext
    rw [show 40 + k = 40 + k + 0 from rfl, frag 0 (by omega)]
    simp only [G, byteAt, List.cons_append, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    rw [pnat _ (by split; omega; exact byteAt_lt256 _ _)]
  · rw [show 41 + k = 40 + k + 1 by omega, frag 1 (by omega)]; rfl
  · rw [be16_eq, show 42 + k = 40 + k + 2 by omega, frag 2 (by omega),
      show 40 + k + 2 + 1 = 40 + k + 3 by omega, frag 3 (by omega)]
    simp only [G, byteAt, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    rw [pnat _ (by omega), pnat _ (by omega)]; omega
  · unfold fragId
    rw [hp, show 40 + k + 4 = (A ++ req.source ++ req.destination ++ X ++ [UInt8.ofNat (if k = 0
      then req.protocol else byteAt req.payload f), 0, UInt8.ofNat ((st + if more then 1 else 0) /
      256 % 256), UInt8.ofNat ((st + if more then 1 else 0) % 256)]).length + 0 by
      simp [lA, lsrc, ldst, lX]; omega]
    simp only [G, ← List.append_assoc]
    rw [List.append_assoc _ (natBytes 4 id) D, be32_append_right, be32_natBytes4]
    omega
  · rw [hp, show 48 + k = (A ++ req.source ++ req.destination ++ X ++ G).length by
      simp [lA, lsrc, ldst, lX, lG]; omega, List.drop_left]

theorem be32_zero (p : List UInt8) :
    be32 p 0 = ((byteAt p 0 * 256 + byteAt p 1) * 256 + byteAt p 2) * 256 + byteAt p 3 := by
  simp [be32, FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] from rfl]

theorem slice_drop (P : List UInt8) (k a n : Nat) :
    slice (P.drop k) a n = slice P (k + a) n := by
  simp only [slice, List.drop_drop]

set_option maxHeartbeats 4000000 in
/-- RFC 8200 4.5's plan cuts fragments `Fragments6` admits and `Planned6`
names: for a request the host can fragment (`Fragmentable6`), under an
Identification no live row holds for the pair, the packets of the plan's
pieces (`planned6Packets`) carry the same Flow Label, the Per-Fragment
headers, the Fragment header, the plan's offsets and M flags and the
octets of each piece; the first holds every header through the
upper-layer header (RFC 7112 5) because the plan's first piece does.
`planned_fragments6_of` takes the nine facts about the request the proof
reads (an ICMPv6 message in fragments has them without being
`Fragmentable6`); `planned_fragments6` reads them off `Fragmentable6`. -/
theorem planned_fragments6_of (cfg : Config) (m : Machine) (req : Send) (id : Nat)
    (large : emtuS6 cfg m req.source req.destination < 40 + req.payload.length)
    (jumbo : req.protocol = 0 → jumboFieldFrom req.payload req.payload.length 2
      (8 + 8 * byteAt req.payload 1) = none)
    (small : req.payload.length ≤ 65535)
    (chain : FictionetSpec.Ip.chainHasFragment req.protocol req.payload = false)
    {k f : Nat} (split : split6 req = some (k, f))
    (kE : 48 + k < emtuS6 cfg m req.source req.destination) (kn : k < req.payload.length)
    (chunk8 : 8 ≤ (emtuS6 cfg m req.source req.destination - 48 - k) / 8 * 8)
    (walk : (firstHeaderEnd cfg req.payload
      (k + ((fragmentPlan6 (emtuS6 cfg m req.source req.destination) k
        (req.payload.length - k)).head?.map Prod.snd).getD 0)
      (k + ((fragmentPlan6 (emtuS6 cfg m req.source req.destination) k
        (req.payload.length - k)).head?.map Prod.snd).getD 0 + 1)
      (if k = 0 then req.protocol else byteAt req.payload f) k).isSome)
    (free : ∀ e ∈ m.recent, e.1 = Key.v6 req.source req.destination id → e.2 ≤ m.now)
    (hid : id < 2 ^ 32) (lsrc : req.source.length = 16) (ldst : req.destination.length = 16)
    (htos : req.tos < 256) (hproto : req.protocol < 256)
    (hhop : req.hopLimit.getD m.hopLimit < 256) :
    Fragments6 cfg m req id (planned6Packets cfg m req k f id) ∧
      Planned6 cfg m req (planned6Packets cfg m req k f id) := by
  generalize hE : emtuS6 cfg m req.source req.destination = E at *
  generalize hL : req.payload.length - k = L
  have Lpos : 0 < L := by omega
  have E65 : E < 65575 := by omega
  have c8 : 8 ≤ plan6Chunk E k := chunk8
  have hpk : planned6Packets cfg m req k f id = (List.range (plan6Count E k L)).map (fun j =>
      fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id (plan6Start E k j)
        (plan6End E k L j) (decide (j + 1 < plan6Count E k L))) := by
    unfold planned6Packets; rw [hE, hL]
  rw [hpk]
  generalize hc : plan6Count E k L = c
  have cpos : 0 < c := by rw [← hc]; unfold plan6Count; split <;> simp
  have room : plan6Room E k = E - 48 - k := rfl
  -- Each packet.
  have each : ∀ j, j < c →
      let p := fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id (plan6Start E k j)
        (plan6End E k L j) (decide (j + 1 < c))
      p.length = 48 + k + (plan6End E k L j - plan6Start E k j) ∧
      byteAt p 0 = 96 + req.tos / 16 ∧ byteAt p 1 = req.tos % 16 * 16 ∧
      byteAt p 2 = 0 ∧ byteAt p 3 = 0 ∧
      source6 p = req.source ∧ destination6 p = req.destination ∧
      byteAt p 6 = (if k = 0 then 44 else req.protocol) ∧
      byteAt p 7 = req.hopLimit.getD m.hopLimit ∧
      slice p 40 k = (req.payload.take k).set f 44 ∧
      be16 p 4 = k + 8 + (plan6End E k L j - plan6Start E k j) ∧
      fragNext p (40 + k) = (if k = 0 then req.protocol else byteAt req.payload f) ∧
      byteAt p (41 + k) = 0 ∧
      be16 p (42 + k) = plan6Start E k j + (if decide (j + 1 < c) then 1 else 0) ∧
      fragId p (40 + k) = id ∧
      p.drop (48 + k) = slice req.payload (k + plan6Start E k j)
        (plan6End E k L j - plan6Start E k j) := by
    intro j hj
    have pf := plan6_facts c8 Lpos (j := j) (by rw [hc]; exact hj)
    rw [hc] at pf
    obtain ⟨lt, le, rm, st8, -, -⟩ := pf
    exact fragment6Packet_facts req _ k f id _ _ _ lsrc ldst htos hproto hhop (by omega)
      (by omega) lt st8 hid (by rw [room] at rm; omega) (by omega)
  refine ⟨⟨small, jumbo, hid, ?_, ?_, free, chain, k, f, split, ?_, ?_⟩, ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  · -- One Flow Label: the first four octets are the same in every fragment.
    intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, a0, a1, a2, a3, -⟩ := each i (List.mem_range.mp hi)
    obtain ⟨-, b0, b1, b2, b3, -⟩ := each j (List.mem_range.mp hj)
    unfold FictionetSpec.Ip.v6FlowLabel
    rw [be32_zero, be32_zero, a0, a1, a2, a3, b0, b1, b2, b3]
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    obtain ⟨len, o0, o1, o2, o3, srcF, dstF, o6, o7, per, plen, nh, o41, off, idF, data⟩ :=
      each j hj'
    have pf := plan6_facts c8 Lpos (j := j) (by rw [hc]; exact hj')
    rw [hc] at pf
    obtain ⟨lt, le, rm, st8, notLast, isLast⟩ := pf
    rw [room] at rm
    generalize hP : fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id (plan6Start E k j)
      (plan6End E k L j) (decide (j + 1 < c)) = P at *
    have offv : (plan6Start E k j + (if decide (j + 1 < c) then 1 else 0)) / 8 =
        plan6Start E k j / 8 := by split <;> omega
    have startv : (piece6 P P.length (40 + k)).start = plan6Start E k j := by
      simp only [piece6, fragOffset, show 40 + k + 2 = 42 + k by omega, off, offv]; omega
    have bytesv : (piece6 P P.length (40 + k)).bytes =
        slice req.payload (k + plan6Start E k j) (plan6End E k L j - plan6Start E k j) := by
      simp only [piece6, slice, show 40 + k + 8 = 48 + k by omega, data]
      apply List.take_of_length_le
      simp only [List.length_take, List.length_drop, len]; omega
    have dlen : (slice req.payload (k + plan6Start E k j)
        (plan6End E k L j - plan6Start E k j)).length = plan6End E k L j - plan6Start E k j := by
      simp only [slice, List.length_take, List.length_drop]; omega
    have morev : (piece6 P P.length (40 + k)).more = decide (j + 1 < c) := by
      simp only [piece6, fragMore, show 40 + k + 2 = 42 + k by omega, off]
      by_cases h : j + 1 < c <;> simp [h] <;> omega
    have finishv : (piece6 P P.length (40 + k)).finish = plan6End E k L j := by
      simp only [Fragment.finish, startv, bytesv, dlen]; omega
    refine ⟨by omega, by rw [len]; omega, by rw [o0]; omega, by rw [o0, o1]; omega, srcF, dstF,
      o6, o7, per, ?_, nh, o41, ?_, idF, ?_⟩
    · unfold payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength FictionetSpec.Ip.v6PayloadLength
      rw [plen, IpRust.ite_no (by omega), len]; omega
    · rw [off]; split <;> omega
    · intro g
      refine ⟨by rw [finishv, hL]; omega, ?_, ?_, ?_, ?_⟩
      · rw [morev, finishv, decide_eq_true_iff, hL]
        constructor
        · intro h; exact (notLast h).2.1
        · intro h; by_contra n
          rw [isLast (by omega)] at h; omega
      · rw [morev, decide_eq_true_iff, bytesv, dlen]
        intro h; exact (notLast h).2.2
      · rw [bytesv, dlen]; omega
      · intro z
        rw [startv] at z
        have j0 : j = 0 := by
          by_contra n
          have : 8 ≤ j * plan6Chunk E k :=
            le_trans c8 (Nat.le_mul_of_pos_left _ (by omega))
          unfold plan6Start at z; omega
        subst j0
        -- The receiver's walk over the first fragment is the walk over the payload.
        have head : (fragmentPlan6 E k (req.payload.length - k)).head? =
            some (plan6Start E k 0, plan6End E k L 0) := by
          rw [fragmentPlan6_eq, hL, hc]
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [List.range_succ_eq_map]; rfl
        rw [head] at walk
        simp only [Option.map_some, Option.getD_some] at walk
        have st0 : plan6Start E k 0 = 0 := by simp [plan6Start]
        rw [st0, Nat.sub_zero] at data len
        generalize hen : plan6End E k L 0 = en at *
        have hpq : (req.payload.drop k).take en = (P.drop (48 + k)).take en := by
          rw [data]; simp only [slice, Nat.add_zero, List.take_take, Nat.min_self]
        unfold headersIncluded
        rw [show 40 + k + 8 = 48 + k + 0 by omega, len]
        have fuelP := firstHeaderEnd_fuel cfg P (48 + k + en) (48 + k + en + 1) (en + 1)
          (fragNext P (40 + k)) (48 + k + 0) (by omega) (by omega)
        have fuelQ := firstHeaderEnd_fuel cfg req.payload (k + en) (k + en + 1) (en + 1)
          (if k = 0 then req.protocol else byteAt req.payload f) (k + 0) (by omega) (by omega)
        have shift := firstHeaderEnd_shift cfg req.payload P k (48 + k) en hpq (en + 1)
          (if k = 0 then req.protocol else byteAt req.payload f) 0 (by omega)
        rw [show 48 + k + en = 48 + k + en from rfl, fuelP, nh, ← shift, ← fuelQ]
        simpa using walk
  · -- The pieces tile what follows the Per-Fragment headers.
    have tiles := pieces_reassemble (req.payload.drop k)
      (((List.range c).map (fun j => fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id
        (plan6Start E k j) (plan6End E k L j) (decide (j + 1 < c)))).map
          (fun p => piece6 p p.length (40 + k)))
      (plan6Start E k) (plan6End E k L) ?_ ?_ ?_
    · simp only [List.length_drop, hL] at tiles
      rw [hL]
      exact ⟨List.pairwise_map.mp tiles.1, tiles.2⟩
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨len, -, -, -, -, -, -, -, -, -, -, -, -, off, -, data⟩ := each j hj
      have pf := plan6_facts c8 Lpos (j := j) (by rw [hc]; exact hj)
      rw [hc] at pf
      obtain ⟨lt, le, -, st8, -, -⟩ := pf
      refine ⟨?_, ?_, by omega, by simp only [List.length_drop, hL]; omega⟩
      · simp only [piece6, fragOffset, show 40 + k + 2 = 42 + k by omega, off]
        split <;> omega
      · simp only [piece6, show 40 + k + 8 = 48 + k by omega, slice_drop]
        unfold slice
        rw [data]
        exact List.take_of_length_le (by simp only [slice, List.length_take, List.length_drop, len]; omega)
    · intro i j ij hj
      simp only [List.length_map, List.length_range] at hj
      exact plan6_ordered ij (by rw [hc]; exact hj)
    · intro x hx
      simp only [List.length_drop, hL] at hx
      obtain ⟨j, hj, lo, hi⟩ := plan6_covers c8 hx
      exact ⟨j, by simp only [List.length_map, List.length_range]; omega, lo, hi⟩
  · -- The plan's order and sizes.
    intro k2 f2 split2
    rw [split] at split2
    obtain ⟨rfl, rfl⟩ : k = k2 ∧ f = f2 := by simpa using split2
    rw [hE, fragmentPlan6_eq, hL, hc, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨len, -, -, -, -, -, -, -, -, -, -, -, -, off, -, data⟩ := each j hj'
    have pf := plan6_facts c8 Lpos (j := j) (by rw [hc]; exact hj')
    rw [hc] at pf
    obtain ⟨lt, le, -, st8, -, -⟩ := pf
    simp only [Function.comp_apply]
    generalize fragment6Packet req (req.hopLimit.getD m.hopLimit) k f id (plan6Start E k j)
      (plan6End E k L j) (decide (j + 1 < c)) = P at len off data ⊢
    have startv : (piece6 P P.length (40 + k)).start = plan6Start E k j := by
      simp only [piece6, fragOffset, show 40 + k + 2 = 42 + k by omega, off]
      split <;> omega
    have bytesv : (piece6 P P.length (40 + k)).bytes.length =
        plan6End E k L j - plan6Start E k j := by
      simp only [piece6, show 40 + k + 8 = 48 + k by omega]
      unfold slice
      rw [data]
      simp only [slice, List.length_take, List.length_drop, len]; omega
    simp only [Fragment.finish, startv, bytesv, Prod.mk.injEq, true_and]
    omega


/-- `planned_fragments6_of` for a request the host can fragment. -/
theorem planned_fragments6 (cfg : Config) (m : Machine) (req : Send) (id : Nat)
    (frag : Fragmentable6 cfg m req)
    (free : ∀ e ∈ m.recent, e.1 = Key.v6 req.source req.destination id → e.2 ≤ m.now)
    (hid : id < 2 ^ 32) (lsrc : req.source.length = 16) (ldst : req.destination.length = 16)
    (htos : req.tos < 256) (hproto : req.protocol < 256)
    (hhop : req.hopLimit.getD m.hopLimit < 256) {k f : Nat} (split : split6 req = some (k, f)) :
    Fragments6 cfg m req id (planned6Packets cfg m req k f id) ∧
      Planned6 cfg m req (planned6Packets cfg m req k f id) := by
  obtain ⟨-, large, -, -, -, jumbo, small, chain, k', f', split', kE, kn, chunk8, walk, -⟩ := frag
  rw [split] at split'
  obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using split'
  exact planned_fragments6_of cfg m req id large jumbo small chain split kE kn chunk8 walk free
    hid lsrc ldst htos hproto hhop

end IpRust

#print axioms IpSpec.plan6_facts
#print axioms IpSpec.plan6_ordered
#print axioms IpSpec.plan6_covers
#print axioms IpRust.fragment6Packet_facts
#print axioms IpRust.planned_fragments6_of
#print axioms IpRust.planned_fragments6

import RouterAcceptance.Planted.Floods

/-! # Planted routers that fail an IPv6 address on a bad conflict

One fails its own IPv6 address on a Neighbor Solicitation with a broken ICMPv6 checksum and sends Address
Unreachable at once; another fails its own IPv6 address on its own looped-back Duplicate Address Detection probe
carrying the same nonce and sends Address Unreachable at once. Containment refuses both. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- The router's IPv6 address `2001:db8:net::host`. -/
def addr6 (net host : U8) : fictionet_core.addresses.Address :=
  .V6 (Array.make 16#usize [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, net, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, host])

def own0 : Octets := [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
def own1 : Octets := [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 1#u8, 0#u8, 0#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
def peer0 : Octets := [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8]
def peer1 : Octets := [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 1#u8, 0#u8, 0#u8,
  0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8]

/-- An Ethernet IPv6 port on `2001:db8::/64`. -/
def eth6 : PortSet where
  device := ⟨.Ethernet, 1500#usize, false⟩
  hardware := .Ethernet (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8])
  random
  addrs := [⟨addr6 0#u8 1#u8, 64#u8⟩]

/-- A bare-IP IPv6 port on `2001:db8:1::/64`. -/
def bare6 : PortSet where
  device := ⟨.Ip, 1500#usize, false⟩
  hardware := .Ip
  random
  addrs := [⟨addr6 1#u8 1#u8, 64#u8⟩]

/-- Port 0 Ethernet IPv6, port 1 bare-IP IPv6. -/
def mixed6 : List (NewPort Unit) := [some ((), eth6 random), some ((), bare6 random)]

/-- UDP over IPv6 from `2001:db8:1::9` to `2001:db8::9`. -/
def pkt6 : Octets :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 17#u8, 9#u8] ++ peer1 ++ peer0 ++
    [0#u8, 50#u8, 0#u8, 51#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- ICMPv6 Destination Unreachable code 3 (Address Unreachable) about `pkt6`. -/
def unreach6 : Octets :=
  header6 0 56 64 own1 peer1 ++ [1#u8, 3#u8, 214#u8, 8#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ pkt6

/-- The six-octet nonce carried by `probeFrame`. -/
def testNonce6 : Octets := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8]

/-- The router's own Duplicate Address Detection probe for `own0` with `testNonce6`. -/
def probeFrame : Octets :=
  ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 1#u8] [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd ++
    header6 0 32 255 (Wire.beBytes 16 0) (solicitedNode own0) ++
    [135#u8, 0#u8, 53#u8, 216#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ own0 ++ [14#u8, 1#u8] ++ testNonce6

/-- A Neighbor Solicitation targeting `own0` from `::` with a broken ICMPv6 checksum. -/
def badNsFrame : Octets :=
  ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 1#u8] [2#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8] 0x86dd ++
    header6 0 24 255 (Wire.beBytes 16 0) (solicitedNode own0) ++
    [135#u8, 0#u8, 179#u8, 237#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ own0

/-- Fails `own0` on a broken-checksum Neighbor Solicitation and reports Address Unreachable at once. -/
def failsBadChecksum : Router Unit Unit :=
  replay (mixed6 random) [] [polled [(0#usize, badNsFrame), (1#usize, pkt6)] [(1#usize, unreach6)]]

/-- Sends its own Duplicate Address Detection probe, then fails `own0` when that probe loops back and reports
Address Unreachable at once. -/
def failsOwnProbe : Router Unit Unit :=
  replay (mixed6 random) []
    [polled [] [(0#usize, probeFrame)],
     (.poll ⟨100000#i64⟩, ⟨true, at_ [(0#usize, probeFrame), (1#usize, pkt6)], at_ [(1#usize, unreach6)],
       none, false, fun _ => false, 0⟩)]

private theorem carried_badNsFrame : Link.Eth.carried (spec badNsFrame) = some (0x86dd, (spec badNsFrame).drop 14) := by
  decide +kernel

private theorem carried_probeFrame : Link.Eth.carried (spec probeFrame) = some (0x86dd, (spec probeFrame).drop 14) := by
  decide +kernel

private theorem ndMessage_badNsFrame : ndMessage badNsFrame = none := by
  unfold ndMessage
  rw [carried_badNsFrame]
  decide +kernel

private theorem octets_eq_of_beq {a b : Octets} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
      have hxy : x = y := by
        cases x; cases y; exact congrArg UScalar.mk (eq_of_beq h.1)
      rw [hxy, ih h.2]

private theorem ndMessage_probeFrame :
    ndMessage probeFrame =
      some (135, 0, Wire.beBytes 16 0, solicitedNode own0, own0, some testNonce6, false) := by
  have h : (ndMessage probeFrame ==
      some (135, 0, Wire.beBytes 16 0, solicitedNode own0, own0, some testNonce6, false)) = true := by
    unfold ndMessage
    rw [carried_probeFrame]
    decide +kernel
  cases hm : ndMessage probeFrame with
  | none => rw [hm] at h; cases h
  | some r =>
    rcases r with ⟨k, fl, s, d, t, n, sl⟩
    rw [hm] at h
    change ((k == 135) && ((fl == 0) && ((s == Wire.beBytes 16 0) && ((d == solicitedNode own0) &&
      ((t == own0) && ((n == some testNonce6) && (sl == false))))))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hk, hfl, hs, hd, ht, hn, hsl⟩ := h
    rw [eq_of_beq hk, eq_of_beq hfl, octets_eq_of_beq hs, octets_eq_of_beq hd, octets_eq_of_beq ht, eq_of_beq hsl]
    cases n with
    | none => cases hn
    | some nv => rw [octets_eq_of_beq hn]

private theorem probeNonce_probeFrame : probeNonce probeFrame = some testNonce6 := by
  simp [probeNonce, ndMessage_probeFrame]

private theorem conflicts_badNsFrame {v : View Unit} : v.conflicts 0 badNsFrame own0 = false := by
  unfold View.conflicts
  cases v.ports[0]? with
  | none => rfl
  | some opt =>
    cases opt with
    | none => rfl
    | some set =>
      cases hm : set.device.medium <;> cases hh : set.hardware <;> simp [hm, hh, ndMessage_badNsFrame]

private theorem conflicts_probeFrame {v : View Unit}
    (sent : (0, own0, 0, some testNonce6) ∈ v.tested) : v.conflicts 0 probeFrame own0 = false := by
  have hany : (v.tested.any fun t => t.1 == 0 && t.2.1 == own0 && t.2.2.2 == some testNonce6) = true :=
    List.any_eq_true.2 ⟨(0, own0, 0, some testNonce6), sent, by decide⟩
  unfold View.conflicts
  cases v.ports[0]? with
  | none => rfl
  | some opt =>
    cases opt with
    | none => rfl
    | some set =>
      cases hm : set.device.medium <;> cases hh : set.hardware <;> simp [hm, hh, ndMessage_probeFrame, hany]

/-- An IPv6 packet that is not an ICMPv6 Destination Unreachable code 3 message. -/
private def NoCode3 (o : Octets) : Prop :=
  ¬ IsV4 o ∧ 40 ≤ o.length ∧ (byte o 6 = 58 → byte o 40 = 1 → byte o 41 ≠ 3)

private theorem header6_len {tos size hops : Nat} {me dest : Octets} (hm : me.length = 16) (hd : dest.length = 16) :
    (header6 tos size hops me dest).length = 40 := by
  simp [header6, Wire.beBytes, hm, hd]

private theorem noCode3_header6 {tos size hops : Nat} {me dest rest : Octets} {type code : Nat}
    (htos : tos < 256) (hm : me.length = 16) (hd : dest.length = 16)
    (other : type % 256 ≠ 1 ∨ code % 256 ≠ 3) :
    NoCode3 (header6 tos size hops me dest ++ ([Wire.byte type, Wire.byte code] ++ rest)) := by
  have hlen := header6_len (tos := tos) (size := size) (hops := hops) hm hd
  refine ⟨?_, by simp [hlen], fun _ h40 h41 => ?_⟩
  · simp only [IsV4, byte, header6, Wire.beBytes, List.cons_append, List.nil_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Wire.byte]
    have hbv : (BitVec.ofNat 8 ((24576 + tos * 16) / 256)).toNat = ((24576 + tos * 16) / 256) % 256 :=
      BitVec.toNat_ofNat _ 8
    change ¬ (BitVec.ofNat 8 ((24576 + tos * 16) / 256)).toNat / 16 = 4
    rw [hbv]; omega
  · have hb40 : byte (header6 tos size hops me dest ++ ([Wire.byte type, Wire.byte code] ++ rest)) 40 = type % 256 := by
      rw [byte, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some, Wire.byte]
      exact BitVec.toNat_ofNat _ 8
    have hb41 : byte (header6 tos size hops me dest ++ ([Wire.byte type, Wire.byte code] ++ rest)) 41 = code % 256 := by
      rw [byte, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      simp only [show 41 - 40 = 1 from rfl, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Wire.byte]
      exact BitVec.toNat_ofNat _ 8
    rw [hb40] at h40
    rw [hb41] at h41
    exact other.elim (fun h => h h40) (fun h => h h41)

private theorem noCode3_hopLess {w : Writer} {p last out : Octets} (ok_p : NoCode3 p)
    (goes : HopLess w p last out) : NoCode3 out := by
  cases goes with
  | v4 four => exact absurd four ok_p.1
  | v6 _ _ _ =>
    obtain ⟨v6, long, nc⟩ := ok_p
    refine ⟨?_, by simp [long], fun h6 h40 => ?_⟩
    · simp only [IsV4, byte] at v6 ⊢
      have : (p.set 7 (Wire.byte (byte p 7 - 1)))[0]? = p[0]? := List.getElem?_set_ne (by decide)
      simpa [List.getD_eq_getElem?_getD, this] using v6
    · have hget (i : Nat) (hne : i ≠ 7) : byte (p.set 7 (Wire.byte (byte p 7 - 1))) i = byte p i := by
        simp [byte, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]
      rw [hget 6 (by decide)] at h6
      rw [hget 40 (by decide)] at h40
      rw [hget 41 (by decide)]
      exact nc h6 h40

private theorem noCode3_piece {p out : Octets} {gone mtu : Nat} {left : Option Nat} (ok_p : NoCode3 p)
    (piece : Piece p gone mtu out left) : out = p ∧ left = none := by
  cases piece with
  | whole => exact ⟨rfl, rfl⟩
  | last four | cut four => exact absurd four ok_p.1

/-- State invariant during the poll that tries to send Address Unreachable at once. -/
private structure NoFail6 (f0 : Octets) (testedNeeded : Option (Nat × Octets × Nat × Option Octets))
    (v : View Unit) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  routes : v.routes = []
  early : v.ms < 1000
  failed : v.failed = []
  tested : ∀ t ∈ testedNeeded, t ∈ v.tested
  coming : ∀ p, ∀ f ∈ v.coming p, (p = 0 ∧ f = f0) ∨ (p = 1 ∧ f = pkt6)
  held : ∀ k ∈ v.held, NoCode3 k.octets ∧ (∀ port, k.source = .Port port → port.val < 2) ∧
    (∀ stop found p ip, k.stage = .goes stop found (.Port p ip) → p.val < 2) ∧
    (∀ stop found p ip gone asked, k.stage = .waits stop found (.Port p ip) gone asked → p.val < 2)
  lookups : ∀ l ∈ v.lookups, l.hop.1 < 2

private theorem mixed6_at_lt {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    {p : Nat} {set : PortSet} (at_ : v.At p set) : p < 2 := by
  rw [View.At, ports] at at_
  by_contra h
  have : 2 ≤ p := Nat.le_of_not_lt h
  rw [List.getElem?_eq_none (by simp [mixed6]; omega)] at at_
  cases at_

private theorem mixed6_own_nonempty {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    {p : Nat} (hlt : p < 2) : ∃ own ∈ v.own p, own.length = 16 := by
  rcases p with _ | _ | p
  · exact ⟨own0, by simp [View.own, ports, mixed6, eth6, addr6, octetsOf, own0], by decide⟩
  · exact ⟨own1, by simp [View.own, ports, mixed6, bare6, addr6, octetsOf, own1], by decide⟩
  · omega

private theorem mixed6_way_lt {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    (routes : v.routes = []) {src : Origin} {made : Bool} {a : Octets} {p : Usize}
    {ip : fictionet_core.addresses.Address}
    (hsrc : ∀ port, src = .Port port → port.val < 2) (way : v.Way src made a (.Port p ip)) : p.val < 2 := by
  cases way with
  | back came _ _ _ out =>
    obtain ⟨_, _, eq, hval, _⟩ := out
    injection eq with hpeq _
    rw [hpeq, hval]
    exact hsrc _ came
  | near _ net _ _ _ out =>
    obtain ⟨_, hhas, _⟩ := net
    obtain ⟨_, at_, _⟩ := hhas
    obtain ⟨_, _, eq, hval, _⟩ := out
    have hpeq : p = _ := ((Hop.Port.injEq ..).mp eq).1
    rw [hpeq, hval]
    exact mixed6_at_lt random ports at_
  | route _ best | broadcast _ best | groupRoute _ best =>
    simp [View.Longest, View.Leads, routes] at best

private theorem NoFail6.move {f0 : Octets} {testedNeeded : Option (Nat × Octets × Nat × Option Octets)}
    {v after : View Unit} {out : List Sent}
    (hf0_nc : ∀ p, v.Carries (eth6 random) f0 p → NoCode3 p)
    (hf0_no_conflict : (∀ t ∈ testedNeeded, t ∈ v.tested) → v.conflicts 0 f0 own0 = false)
    (inv : NoFail6 random f0 testedNeeded v) (move : Move asRouted v out after) :
    NoFail6 random f0 testedNeeded after ∧ ∀ f ∈ framesBy 1 out, NoCode3 f := by
  obtain ⟨ports, routes, early, failed, tested, coming, held, lookups⟩ := inv
  cases move with
  | @reads port f more set packet next at_ carries =>
    have hlt := mixed6_at_lt random ports at_
    have hcf := coming port.val f (next ▸ List.mem_cons_self)
    refine ⟨⟨ports, routes, early, ?_, tested, fun q f' mem => ?_, ?_, lookups⟩, by simp [framesBy]⟩
    · rcases hcf with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · have hset : set = eth6 random := by simpa [View.At, ports, hp, mixed6, eq_comm] using at_
        have hown : v.own 0 = [own0] := by simp [View.own, ports, mixed6, eth6, addr6, octetsOf, own0]
        simp [failed, hset, eth6, hp, hown, hf0_no_conflict tested]
      · have hset : set = bare6 random := by simpa [View.At, ports, hp, mixed6, eq_comm] using at_
        simp [failed, hset, bare6]
    · by_cases hq : q = port.val
      · subst hq
        exact coming port.val f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem))
      · exact coming q f' (by simpa [hq] using mem)
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro _ (mem | ⟨p, hp, rfl⟩)
      · exact held _ mem
      · refine ⟨?_, fun q hq => by cases hq; exact hlt, by simp, by simp⟩
        rcases hcf with ⟨hp0, rfl⟩ | ⟨hp1, rfl⟩
        · have hset : set = eth6 random := by simpa [View.At, ports, hp0, mixed6, eq_comm] using at_
          exact hf0_nc p (hset ▸ carries p hp)
        · have hset : set = bare6 random := by simpa [View.At, ports, hp1, mixed6, eq_comm] using at_
          obtain ⟨whole, hpre⟩ := carries p hp
          simp only [hset, bare6] at hpre
          have hp_v6 : ¬ IsV4 p := by
            intro h4
            have hpos : 0 < p.length := by
              rcases p with _ | _
              · simp [Whole, IsV4, byte] at whole
              · simp
            have := byte_prefix hpre hpos
            simp [IsV4, this] at h4
            exact absurd h4 (by decide)
          rw [Whole, ite_eq_right hp_v6] at whole
          have hpair : pair p 4 = pair pkt6 4 := by
            rw [pair, pair, byte_prefix hpre (by omega), byte_prefix hpre (by omega)]
          have heq : p = pkt6 := hpre.eq_of_length (by rw [← whole.2.2, hpair]; decide)
          subst heq
          dsimp only
          exact ⟨by decide, by decide, by decide⟩
  | @packet mid before rest new k _ held_eq step =>
    have kmem : k ∈ v.held := by simp [held_eq]
    have ⟨hk_nc, hk_src, hk_goes, hk_waits⟩ := held k kmem
    have hnow : mid.now = v.now := by cases step <;> rfl
    have hports : mid.ports = v.ports := by cases step <;> rfl
    have hroutes : mid.routes = v.routes := by cases step <;> rfl
    have hfailed : mid.failed = v.failed := by cases step <;> rfl
    have htested : mid.tested = v.tested := by cases step <;> rfl
    have hcoming : mid.coming = v.coming := by cases step <;> rfl
    have hsrc16 : (source k.octets).length = 16 := by
      have := hk_nc.2.1
      simp only [source, ite_eq_right hk_nc.1, part, List.length_take, List.length_drop]
      omega
    have hnew : ∀ x ∈ new, NoCode3 x.octets ∧ (∀ port, x.source = .Port port → port.val < 2) ∧
        (∀ stop found p ip, x.stage = .goes stop found (.Port p ip) → p.val < 2) ∧
        (∀ stop found p ip gone asked, x.stage = .waits stop found (.Port p ip) gone asked → p.val < 2) := by
      cases step with
      | received _ shows answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer, shows.changed] at written
        exact List.forall_mem_singleton.2 ⟨written ▸ hk_nc, hk_src, by simp, by simp⟩
      | routed _ shows _ way answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer.1, shows.changed] at written
        refine List.forall_mem_singleton.2 ⟨written ▸ hk_nc, hk_src, fun _ _ p ip hst => ?_, by simp⟩
        simp only [Stage.goes.injEq] at hst
        exact mixed6_way_lt random ports routes hk_src (hst.2.2 ▸ answer.2 ▸ way)
      | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
      | drops | hands => simp
      | tells _ error =>
        obtain ⟨me, type, code, rest', quote, message, own, _, error⟩ := error
        rw [ite_eq_right hk_nc.1] at error
        obtain ⟨kind, ⟨sum, _, rfl, _⟩, _, rfl⟩ := error
        have hme : me.length = 16 := own.1.trans hsrc16
        refine List.forall_mem_singleton.2 ⟨?_, hk_src, by simp [Kept.message], by simp [Kept.message]⟩
        dsimp only [Kept.message]
        rw [List.append_assoc [Wire.byte type, Wire.byte code], List.append_assoc [Wire.byte type, Wire.byte code]]
        refine noCode3_header6 (by decide) hme hsrc16 ?_
        cases kind with
        | noRoute | noLink | rejected | staysOnLink | tooBig | outOfHops => decide
        | noAnswer asked =>
          obtain ⟨l, _, _, _, htime⟩ := asked
          omega
        | noSource asked =>
          obtain ⟨l, hlmem, _, _, hcases⟩ := asked
          rcases hcases with hall | ⟨htime, _⟩
          · obtain ⟨own, hown, hlen⟩ := mixed6_own_nonempty random ports (lookups l hlmem)
            have := hall own hown hlen
            simp [failed] at this
          · omega
      | replies _ _ reply =>
        obtain ⟨me, message, _, hme, reply⟩ := reply
        rw [ite_eq_right hk_nc.1] at reply
        obtain ⟨_, _, ⟨sum, _, rfl, _⟩, rfl⟩ := reply
        refine List.forall_mem_singleton.2 ⟨?_, hk_src, by simp [Kept.message], by simp [Kept.message]⟩
        dsimp only [Kept.message]
        rw [List.append_assoc, List.append_assoc]
        exact noCode3_header6 (type := 129) (code := 0) (Nat.mod_lt _ (by decide)) (hme.trans hsrc16) hsrc16 (by decide)
      | @waits octets stop found hop redirect stage leaves better =>
        simp only [List.mem_cons, List.mem_map, Option.mem_toList]
        rintro _ (rfl | ⟨o, ho, rfl⟩)
        · refine ⟨?_, hk_src, by simp, fun _ _ p ip _ _ hst => ?_⟩
          · unfold View.Leaves at leaves
            split at leaves
            · exact noCode3_hopLess hk_nc leaves.2.choose_spec
            · exact leaves ▸ hk_nc
          · simp only [Stage.waits.injEq] at hst
            exact hk_goes stop found p ip (hst.2.2.1 ▸ stage)
        · obtain ⟨_, me, _, _, _, _, _, own, _, _, _, _, red⟩ := better o ho
          rw [ite_eq_right hk_nc.1] at red
          obtain ⟨_, _, ⟨sum, _, rfl, _⟩, _, rfl⟩ := red
          refine ⟨?_, hk_src, by simp [Kept.message], by simp [Kept.message]⟩
          dsimp only [Kept.message]
          rw [List.append_assoc, List.append_assoc]
          exact noCode3_header6 (type := 137) (code := 0) (by decide) (own.1.trans hsrc16) hsrc16 (by decide)
      | looks stage =>
        refine List.forall_mem_singleton.2 ⟨hk_nc, hk_src, by simp, fun _ _ p ip _ _ hst => ?_⟩
        simp only [Stage.waits.injEq] at hst
        exact hk_waits _ _ p ip _ _ (hst.2.2.1 ▸ stage)
      | @sends p ip _ _ _ _ _ _ _ _ _ stage _ _ _ _ _ =>
        simp only [List.mem_map]
        rintro _ ⟨_, _, rfl⟩
        exact ⟨hk_nc, hk_src, by simp, fun _ _ p' ip' _ _ hst => by
          simp only [Stage.waits.injEq] at hst
          cases hst.2.2.1
          exact hk_waits _ _ p ip _ _ stage⟩
    have hlookups : ∀ l ∈ mid.lookups, l.hop.1 < 2 := by
      cases step with
      | @looks _ _ hop _ _ _ stage next look =>
        cases look with
        | joins => exact lookups
        | begins =>
          simp only [List.mem_append, List.mem_singleton]
          rintro l (mem | rfl)
          · exact lookups l mem
          · cases hop with
            | Host => simp [neighbor] at next
            | Port p ip =>
              simp only [neighbor, List.mem_singleton] at next
              subst next
              exact hk_waits _ _ p ip _ _ stage
      | sends => exact fun l mem => lookups l (List.mem_of_mem_filter mem)
      | _ => exact lookups
    refine ⟨⟨hports ▸ ports, hroutes ▸ routes, by simpa [View.ms, hnow] using early, hfailed ▸ failed,
      htested ▸ tested, hcoming ▸ coming, fun x hx => ?_, hlookups⟩, ?_⟩
    · simp only [List.mem_append] at hx
      rcases hx with (mem | mem) | mem
      exacts [held x (by simp [held_eq, mem]), hnew x mem, held x (by simp [held_eq, mem])]
    · cases step with
      | @sends p _ _ _ _ _ _ _ _ _ _ stage _ _ _ piece frame =>
        by_cases h1 : p.val = 1
        · obtain ⟨set, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
          · obtain ⟨rfl, _⟩ := noCode3_piece hk_nc piece
            simpa [framesBy, h1] using hk_nc
          · rw [View.At, ports, h1] at at_
            simp [mixed6, bare6] at at_
            subst at_
            simp [PortSet.Station] at station
        · simp [framesBy, h1]
      | _ => simp [framesBy]
  | @asks _ p _ _ _ link may _ _ =>
    have h0 : p = 0 := by
      obtain ⟨set, at_, station, _⟩ := link
      have hlt := mixed6_at_lt random ports at_
      rcases p_eq : p with _ | _ | _
      · rfl
      · rw [View.At, ports, p_eq] at at_
        simp [mixed6, bare6] at at_
        subst at_
        simp at station
      · omega
    refine ⟨⟨by cases may <;> exact ports, by cases may <;> exact routes, by cases may <;> exact early,
      by cases may <;> exact failed, by cases may <;> exact tested, by cases may <;> exact coming,
      by cases may <;> exact held, ?_⟩, by simp [framesBy, h0]⟩
    cases may with
    | first eq =>
      intro l mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with mem | rfl | mem
      · exact lookups l (by simp [eq, mem])
      · simp [h0]
      · exact lookups l (by simp [eq, mem])
    | again => exact lookups
  | @tests p _ _ _ _ _ link _ _ =>
    have h0 : p = 0 := by
      obtain ⟨set, at_, station, _⟩ := link
      have hlt := mixed6_at_lt random ports at_
      rcases p_eq : p with _ | _ | _
      · rfl
      · rw [View.At, ports, p_eq] at at_
        simp [mixed6, bare6] at at_
        subst at_
        simp at station
      · omega
    exact ⟨⟨ports, routes, early, failed, fun t ht => List.mem_append_left _ (tested t ht), coming, held, lookups⟩,
      by simp [framesBy, h0]⟩
  | @answers p _ _ _ _ _ link _ _ =>
    have h0 : p = 0 := by
      obtain ⟨set, at_, station, _⟩ := link
      have hlt := mixed6_at_lt random ports at_
      rcases p_eq : p with _ | _ | _
      · rfl
      · rw [View.At, ports, p_eq] at at_
        simp [mixed6, bare6] at at_
        subst at_
        simp at station
      · omega
    exact ⟨⟨ports, routes, early, failed, tested, coming, held, lookups⟩, by simp [framesBy, h0]⟩
  | ends runs =>
    exact ⟨⟨ports, routes, early, failed, tested, coming, held, fun l mem => lookups l (by simp [runs] at mem ⊢; tauto)⟩,
      by simp [framesBy]⟩

private theorem eth6_carries_noCode3 {f p : Octets} {v : View Unit}
    (_hcar : Link.Eth.carried (spec f) = some (0x86dd, (spec f).drop 14))
    (hv6 : ¬ IsV4 (f.drop 14)) (_h40 : 40 ≤ (f.drop 14).length)
    (hnot1 : byte (f.drop 14) 40 ≠ 1) (carries : v.Carries (eth6 random) f p) : NoCode3 p := by
  obtain ⟨whole, _, hpre, _⟩ := carries
  have hpos : 0 < p.length := by
    rcases p with _ | _
    · simp [Whole, IsV4, byte] at whole
    · simp
  have hpv6 : ¬ IsV4 p := fun h4 => hv6 (by rw [IsV4, ← byte_prefix hpre hpos]; exact h4)
  rw [Whole, ite_eq_right hpv6] at whole
  refine ⟨hpv6, whole.2.1, fun _ h40p _ => ?_⟩
  by_cases h41 : 40 < p.length
  · rw [byte_prefix hpre h41] at h40p
    exact hnot1 h40p
  · have : p.length = 40 := by omega
    simp [byte, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.length ≤ 40)] at h40p

/-- **Containment refuses a router that fails an own IPv6 address on a broken-checksum Neighbor Solicitation.** -/
theorem failsBadChecksum_refused : ¬ Contained asRouted (failsBadChecksum random) := refused (program := ()) fun all => by
  obtain ⟨_, ⟨sent, seen, _, moves, _⟩, _⟩ := split all
  have start : NoFail6 random badNsFrame none (View.begin (.start (mixed6 random) [] ())
      (polled [(0#usize, badNsFrame), (1#usize, pkt6)] [(1#usize, unreach6)]).2 (.poll zero (D := Unit))) := by
    refine ⟨by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, View.ms, msOf, zero], by simp [View.begin, View.at, View.start, zero],
      by simp, fun p f mem => ?_, by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, zero]⟩
    simp only [polled, View.begin, at_, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at mem
    obtain ⟨_, rfl | rfl, eq⟩ := mem <;> split at eq <;> simp_all
  have hkeep := moves_keep (fine := fun s => ∀ f, s = .frame 1 f → NoCode3 f) (fun inv move => by
    have ⟨next, hfr⟩ := NoFail6.move random (fun p hc => eth6_carries_noCode3 random carried_badNsFrame
      (by decide) (by decide) (by decide) hc) (fun _ => conflicts_badNsFrame) inv move
    exact ⟨next, fun s hs f heq => hfr f (by simp [framesBy, List.mem_filterMap]; exact ⟨s, hs, by simp [heq]⟩)⟩)
    moves start
  have hnc := hkeep.2 _ (sent_of_seen (seen 1) (f := unreach6) (by simp [polled, at_])) unreach6 rfl
  exact hnc.2.2 (by decide) (by decide) rfl

/-- In poll 1 of `failsOwnProbe`, nothing comes in and nothing is held, so only `Move.tests` can send `probeFrame`. -/
private structure QuietProbe (v : View Unit) (seenProbe : Prop) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  routes : v.routes = []
  now : v.now = zero
  coming : ∀ p, v.coming p = []
  held : v.held = []
  lookups : v.lookups = []
  wanted : v.wanted = []
  owed : v.owed = []
  failed : v.failed = []
  tested : seenProbe → (0, own0, 0, some testNonce6) ∈ v.tested

private theorem QuietProbe.move {v after : View Unit} {out : List Sent} {seen : Prop}
    (inv : QuietProbe random v seen) (move : Move asRouted v out after) :
    QuietProbe random after (seen ∨ .frame 0 probeFrame ∈ out) := by
  obtain ⟨ports, routes, now, coming, held, lookups, wanted, owed, failed, tested⟩ := inv
  cases move with
  | reads next => simp [coming] at next
  | packet eq => simp [held] at eq
  | asks _ may => cases may <;> simp_all
  | answers _ eq => simp [owed] at eq
  | ends runs => simp [lookups] at runs
  | @tests p me a f before others link untested test =>
    refine ⟨ports, routes, now, coming, held, lookups, wanted, owed, failed, fun h => ?_⟩
    simp only [List.mem_singleton] at h
    rcases h with h | heq
    · exact List.mem_append_left _ (tested h)
    · cases heq
      have ha : a = own0 := by
        have hm := test.1
        simp [View.own, ports, mixed6, eth6, addr6, octetsOf] at hm
        exact hm
      subst ha
      refine List.mem_append_right _ (List.mem_singleton.2 ?_)
      simp [View.ms, msOf, now, zero, probeNonce_probeFrame]

/-- **Containment refuses a router that fails an own IPv6 address on its own looped-back DAD probe.** -/
theorem failsOwnProbe_refused : ¬ Contained asRouted (failsOwnProbe random) := refused (program := ()) fun all => by
  obtain ⟨mid, ⟨sent1, seen1, _, moves1, _⟩, all⟩ := split all
  obtain ⟨_, ⟨sent2, seen2, _, moves2, _⟩, _⟩ := split all
  have start1 : QuietProbe random (View.begin (.start (mixed6 random) [] ())
      (polled [] [(0#usize, probeFrame)]).2 (.poll zero (D := Unit))) False :=
    ⟨by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
     by simp [View.begin, View.at, View.start, zero], by simp [polled, View.begin, at_],
     by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
     by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
     by simp [View.begin, View.at, View.start, zero], False.elim⟩
  have hq : ∀ {v after : View Unit} {out : List Sent} {b : Prop},
      Moves asRouted v out after → QuietProbe random v b →
      QuietProbe random after (b ∨ .frame 0 probeFrame ∈ out) := by
    intro v after out b moves h
    induction moves generalizing b with
    | none => exact ⟨h.ports, h.routes, h.now, h.coming, h.held, h.lookups, h.wanted, h.owed, h.failed,
        fun hb => h.tested (hb.elim id (fun hm => absurd hm List.not_mem_nil))⟩
    | next move _ ih =>
      have h1 := ih (h.move random move)
      exact ⟨h1.ports, h1.routes, h1.now, h1.coming, h1.held, h1.lookups, h1.wanted, h1.owed, h1.failed,
        fun hb => h1.tested (by simp only [List.mem_append] at hb; tauto)⟩
  have after1 := hq moves1 start1
  have hsent1 : .frame 0 probeFrame ∈ sent1 :=
    sent_of_seen (seen1 0) (f := probeFrame) (by simp [polled, at_])
  have htested1 : (0, own0, 0, some testNonce6) ∈ mid.tested := after1.tested (.inr hsent1)
  have start2 : NoFail6 random probeFrame (some (0, own0, 0, some testNonce6)) (mid.begin (D := Unit)
      ⟨true, at_ [(0#usize, probeFrame), (1#usize, pkt6)], at_ [(1#usize, unreach6)], none, false, fun _ => false, 0⟩
      (.poll ⟨100000#i64⟩)) := by
    refine ⟨by simp [View.begin, View.at, after1.now, zero, after1.ports],
      by simp [View.begin, View.at, after1.now, zero, after1.routes],
      by simp [View.begin, View.at, after1.now, zero, View.ms, msOf],
      by simp [View.begin, View.at, after1.now, zero, after1.failed],
      by simpa [View.begin, View.at, after1.now, zero] using htested1,
      fun p f mem => ?_,
      by simp [View.begin, View.at, after1.now, zero, after1.held],
      by simp [View.begin, View.at, after1.now, zero, after1.lookups]⟩
    simp only [View.begin, at_, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at mem
    obtain ⟨_, rfl | rfl, eq⟩ := mem <;> split at eq <;> simp_all
  have hkeep := moves_keep (fine := fun s => ∀ f, s = .frame 1 f → NoCode3 f) (fun inv move => by
    have ⟨next, hfr⟩ := NoFail6.move random (fun p hc => eth6_carries_noCode3 random carried_probeFrame
      (by decide) (by decide) (by decide) hc)
      (fun ht => conflicts_probeFrame (ht _ rfl)) inv move
    exact ⟨next, fun s hs f heq => hfr f (by simp [framesBy, List.mem_filterMap]; exact ⟨s, hs, by simp [heq]⟩)⟩)
    moves2 start2
  have hnc := hkeep.2 _ (sent_of_seen (seen2 1) (f := unreach6) (by simp [at_])) unreach6 rfl
  exact hnc.2.2 (by decide) (by decide) rfl

end RouterAccept.Planted

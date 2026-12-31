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
      | drops | hands | cantReceive | cantRoute => simp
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
    (hcar : Link.Eth.carried (spec f) = some (0x86dd, (spec f).drop 14))
    (hv6 : ¬ IsV4 (f.drop 14)) (_h40 : 40 ≤ (f.drop 14).length)
    (hnot1 : byte (f.drop 14) 40 ≠ 1) (carries : v.Carries (eth6 random) f p) : NoCode3 p := by
  obtain ⟨whole, ⟨data, eth, hpre⟩, _⟩ := carries
  unfold EthCarries at eth; rw [hcar] at eth; simp only [Option.some.injEq, Prod.mk.injEq] at eth
  have hdata : data = f.drop 14 := by
    have hmap := eth.2; unfold spec at hmap; rw [← List.map_drop] at hmap
    exact List.map_injective_iff.2 (fun a b h => by cases a; cases b; cases h; rfl) hmap.symm
  subst hdata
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

/-! ## Planted routers that send a Neighbor Solicitation from an unusable or anycast source -/

/-- A Neighbor Solicitation on port 0 for `peer0` sourced from `src`. -/
def nsFromSrc (src : Octets) : Octets :=
  ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8] [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd ++
    header6 0 32 255 src (solicitedNode peer0) ++
    [135#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ peer0 ++
    [1#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

/-- A router on `mixed6` that immediately sends a Neighbor Solicitation for `peer0` from `src`
on poll 1 while port 0's sole IPv6 address `own0` is still tentative. -/
def solicitsWithSource (src : Octets) : Router Unit Unit :=
  replay (mixed6 random) [] [polled [(1#usize, pkt6)] [(0#usize, nsFromSrc src)]]

private theorem byte_append_right {a b : Octets} {i n : Nat} (hlen : a.length = n) (hi : n ≤ i) :
    byte (a ++ b) i = byte b (i - n) := by
  subst hlen
  simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem part_append_right {a b : Octets} {i n k : Nat} (hlen : a.length = n) (hi : n ≤ i) :
    part (a ++ b) i k = part b (i - n) k := by
  subst hlen
  simp [part, List.drop_append, List.drop_eq_nil_of_le hi]

private theorem header6_prefix_len (tos size hops : Nat) :
    (Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] ++ Wire.beBytes 2 size ++ [58#u8, Wire.byte hops]).length = 8 := by
  simp [Wire.length_beBytes]

private theorem header6_src_part (tos size hops : Nat) {me dst rest : Octets} (hme : me.length = 16) :
    part (header6 tos size hops me dst ++ rest) 8 16 = me := by
  unfold header6
  rw [List.append_assoc _ dst, List.append_assoc _ me,
    part_append_right (header6_prefix_len tos size hops) (by decide)]
  simp [part, List.take_append_of_le_length (by omega : 16 ≤ me.length), hme]

private theorem header6_byte8 (tos size hops : Nat) {me dst rest : Octets} (hme : 0 < me.length) :
    byte (header6 tos size hops me dst ++ rest) 8 = byte me 0 := by
  unfold header6
  rw [List.append_assoc _ dst, List.append_assoc _ me,
    byte_append_right (header6_prefix_len tos size hops) (by decide)]
  simp only [Nat.sub_self, byte, List.getD_eq_getElem?_getD, List.getElem?_append_left hme]

private theorem header6_byte6 (tos size hops : Nat) (me dst rest : Octets) :
    byte (header6 tos size hops me dst ++ rest) 6 = 58 := by
  unfold header6
  rw [List.append_assoc _ dst, List.append_assoc _ me, List.append_assoc _ [58#u8, Wire.byte hops]]
  have h6 : (Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] ++ Wire.beBytes 2 size).length = 6 := by
    simp [Wire.length_beBytes]
  rw [byte_append_right h6 (by decide)]
  simp [byte]

/-- An IPv6 packet that is not an ICMPv6 Neighbor Solicitation. -/
private def NotNs6 (p : Octets) : Prop :=
  ¬ IsV4 p ∧ 40 ≤ p.length ∧ (byte p 6 = 58 → byte p 40 ≠ 135)

private theorem notNs6_header6 {tos size hops type code : Nat} {me dst body : Octets}
    (htos : tos < 256) (ht : type < 256) (hme : me.length = 16) (hdst : dst.length = 16) (hne : type ≠ 135) :
    NotNs6 (header6 tos size hops me dst ++ ([Wire.byte type, Wire.byte code] ++ body)) := by
  have hlen : (header6 tos size hops me dst).length = 40 := by
    simp [header6, Wire.length_beBytes, hme, hdst]
  have hnv4 : ¬ IsV4 (header6 tos size hops me dst ++ ([Wire.byte type, Wire.byte code] ++ body)) := by
    simp only [IsV4, byte, header6, Wire.beBytes, List.append_assoc, List.cons_append, List.getD_cons_zero,
      Wire.byte_val]
    omega
  refine ⟨hnv4, by simp [hlen], fun _ => ?_⟩
  rw [byte_append_right hlen (by decide)]
  simp [byte, Wire.byte_val, Nat.mod_eq_of_lt ht, hne]

private theorem notNs6_hopLess {w : Writer} {p last q : Octets} (h : NotNs6 p) (hl : HopLess w p last q) :
    NotNs6 q := by
  cases hl with
  | v4 four => exact absurd four h.1
  | v6 _ _ _ =>
    refine ⟨by simpa [IsV4, byte, List.getD_eq_getElem?_getD] using h.1, by simpa using h.2.1, fun h58 h135 => ?_⟩
    simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide : 7 ≠ 6),
      List.getElem?_set_ne (by decide : 7 ≠ 40)] at h58 h135
    exact h.2.2 h58 h135

private theorem reaches_mac_len6 {v : View Unit} {a mac : Octets}
    (hheard : ∀ x ∈ v.heard, x.1 ≠ 0) (hr : v.Reaches 0 a mac) : mac.length = 6 := by
  rcases hr with ⟨_, h4, _, rfl⟩ | ⟨_, h16, rfl⟩ | ⟨_, rfl⟩ | ⟨f, hm, _⟩
  · simp [h4]
  · simp [h16]
  · rfl
  · exact absurd rfl (hheard _ hm)

private structure SolicitInv (v : View Unit) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  now : v.now = zero
  coming : ∀ p, v.coming p = [] ∨ (p = 1 ∧ v.coming 1 = [pkt6])
  heard : ∀ x ∈ v.heard, x.1 ≠ 0
  owed : ∀ x ∈ v.owed, x.1 ≠ 0
  failed : v.failed = []
  untestedOrTested : (0, own0) ∈ v.untested ∨ ∃ o, (0, own0, 0, o) ∈ v.tested
  testedZero : ∀ t ∈ v.tested, t.2.2.1 = 0
  held : ∀ k ∈ v.held, NotNs6 k.octets

private theorem nsFromSrc_byte12 (src : Octets) : byte (nsFromSrc src) 12 = 0x86 := by
  unfold nsFromSrc
  rw [List.append_assoc, List.append_assoc, List.append_assoc, byte, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by decide : 12 < (ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8]
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd).length)]
  decide

private theorem nsFromSrc_byte20 (src : Octets) : byte (nsFromSrc src) 20 = 58 := by
  unfold nsFromSrc
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    byte_append_right (by decide : (ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8]
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd).length = 14) (by decide)]
  exact header6_byte6 0 32 255 src (solicitedNode peer0) _

private theorem nsFromSrc_byte22 {src : Octets} (hsrc_len : src.length = 16) (hsrc0 : byte src 0 = 0x20) :
    byte (nsFromSrc src) 22 = 0x20 := by
  unfold nsFromSrc
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    byte_append_right (by decide : (ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8]
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd).length = 14) (by decide)]
  rw [header6_byte8 0 32 255 (by omega), hsrc0]

private theorem nsFromSrc_part22 {src : Octets} (hsrc_len : src.length = 16) :
    part (nsFromSrc src) 22 16 = src := by
  unfold nsFromSrc
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    part_append_right (by decide : (ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8]
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd).length = 14) (by decide)]
  exact header6_src_part 0 32 255 hsrc_len

private theorem nsFromSrc_byte54 {src : Octets} (hsrc_len : src.length = 16) :
    byte (nsFromSrc src) 54 = 135 := by
  unfold nsFromSrc
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    byte_append_right (by decide : (ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 9#u8]
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd).length = 14) (by decide)]
  have h40 : (header6 0 32 255 src (solicitedNode peer0)).length = 40 := by
    simp [header6, Wire.length_beBytes, hsrc_len, solicitedNode, peer0]
  rw [byte_append_right h40 (by decide)]
  decide

private theorem SolicitInv.move {src : Octets}
    (hsrc_len : src.length = 16) (hsrc0 : byte src 0 = 0x20)
    (hsrc_forbid : src = own0 ∨ src ∉ [own0])
    {v after : View Unit} {out : List Sent}
    (inv : SolicitInv random v) (move : Move asRouted v out after) :
    SolicitInv random after ∧ .frame 0 (nsFromSrc src) ∉ out := by
  obtain ⟨ports, now, coming, heard, owed, failed, uot, tzero, held⟩ := inv
  cases move with
  | @reads port f more set pkt next at_ carries =>
    have hport1 : port.val = 1 ∧ f = pkt6 ∧ more = [] := by
      rcases coming port.val with h0 | ⟨h1, h1c⟩
      · rw [next] at h0; cases h0
      · rw [h1, h1c] at next; cases next; exact ⟨h1, rfl, rfl⟩
    obtain ⟨hp1, rfl, rfl⟩ := hport1
    have hset : set = bare6 random := by
      unfold View.At at at_; rw [ports, hp1] at at_; simpa [mixed6] using at_.symm
    subst hset
    refine ⟨⟨ports, now, fun p => ?_, fun x hx => ?_, fun x hx => ?_, by simp [bare6, failed], uot, tzero, fun k hk => ?_⟩,
      List.not_mem_nil⟩
    · by_cases h : p = 1
      · left; simp [h, hp1]
      · simpa [hp1, h] using coming p
    · rcases List.mem_append.1 hx with h | h
      · exact heard _ h
      · simp only [List.mem_singleton] at h; rw [h, hp1]; decide
    · rcases List.mem_append.1 hx with h | h
      · exact owed _ h
      · simp only [List.mem_singleton] at h; rw [h, hp1]; decide
    · rcases List.mem_append.1 hk with h | h
      · exact held _ h
      · obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 h
        obtain ⟨whole, hpre⟩ := carries p (Option.mem_toList.1 hpm)
        have hp_v6 : ¬ IsV4 p := by
          intro h4
          have hpos : 0 < p.length := by rcases p with _ | _ <;> simp [Whole, IsV4, byte] at whole ⊢
          have := byte_prefix hpre hpos; simp [IsV4, this] at h4; exact absurd h4 (by decide)
        rw [Whole, ite_eq_right hp_v6] at whole
        have hpair : pair p 4 = pair pkt6 4 := by
          rw [pair, pair, byte_prefix hpre (by omega), byte_prefix hpre (by omega)]
        have heq : p = pkt6 := hpre.eq_of_length (by rw [← whole.2.2, hpair]; decide)
        subst heq; dsimp only; exact ⟨by decide, by decide, by decide⟩
  | ends _ _ => exact ⟨⟨ports, now, coming, heard, owed, failed, uot, tzero, held⟩, List.not_mem_nil⟩
  | @answers p me q f before others link ow _ =>
    exfalso
    obtain ⟨set, hat, hmed, _⟩ := link
    have hp0 : p = 0 := by
      unfold View.At at hat; rw [ports] at hat
      rcases p with _ | _ | _ <;> simp [mixed6, eth6, bare6] at hat
      · rfl
      · subst hat; cases hmed
    exact owed (p, q) (by rw [ow]; simp) hp0
  | @tests p me a f before others link unt test =>
    have hp0 : p = 0 := by
      obtain ⟨set, hat, hmed, _⟩ := link
      unfold View.At at hat; rw [ports] at hat
      rcases p with _ | _ | _ <;> simp [mixed6, eth6, bare6] at hat
      · rfl
      · subst hat; cases hmed
    subst hp0
    have ha : a = own0 := by
      have hm := test.1; simp [View.own, ports, mixed6, eth6, addr6, octetsOf] at hm; exact hm
    subst ha
    refine ⟨⟨ports, now, coming, heard, owed, failed,
      Or.inr ⟨probeNonce f, by simp [View.ms, msOf, now, zero]⟩,
      fun t ht => by
        rcases List.mem_append.1 ht with h | h
        · exact tzero t h
        · simp only [List.mem_singleton] at h; subst h; simp [View.ms, msOf, now, zero],
      held⟩, ?_⟩
    simp only [List.mem_singleton, Sent.frame.injEq, true_and]
    intro hfeq
    obtain ⟨_, _, _, _, _, mac, msg, hreach, _, hf⟩ := test
    have hme6 : me.length = 6 := by obtain ⟨_, _, _, own', _, rfl⟩ := link; exact own'.property
    have hmac6 := reaches_mac_len6 heard hreach
    have hb22 : byte f 22 = 0 := by
      rw [hf, List.append_assoc, List.append_assoc,
        byte_append_right (by simp [ether, hmac6, hme6, Wire.length_beBytes] :
          (ether mac me 0x86dd).length = 14) (by decide),
        header6_byte8 0 msg.length 255 (by simp [Wire.length_beBytes])]
      decide
    have hns22 := nsFromSrc_byte22 hsrc_len hsrc0
    rw [hfeq, hb22] at hns22; exact absurd hns22 (by decide)
  | @asks mid p me a f link may _ question =>
    refine ⟨by cases may <;> exact ⟨ports, now, coming, heard, owed, failed, uot, tzero, held⟩, ?_⟩
    simp only [List.mem_singleton, Sent.frame.injEq]
    rintro ⟨hp0, hfeq⟩
    subst hp0
    have hme6 : me.length = 6 := by obtain ⟨_, _, _, own', _, rfl⟩ := link; exact own'.property
    cases question with
    | @arp own _ _ =>
      have hb12 : byte (ether broadcast me 0x0806 ++ arp 1 me own (Wire.beBytes 6 0) a ++ padding 42) 12 = 8 := by
        rw [ether, List.append_assoc, List.append_assoc, List.append_assoc,
          byte_append_right (by decide : broadcast.length = 6) (by decide),
          byte_append_right hme6 (by decide)]
        simp [byte, Wire.beBytes, Wire.byte_val]
      have hns12 := nsFromSrc_byte12 src
      rw [hfeq, hb12] at hns12; exact absurd hns12 (by decide)
    | @solicit own dst _ mine usable _ written =>
      obtain ⟨_, hown16, mac, msg, hreach, _, hf⟩ := written
      have hmac6 := reaches_mac_len6 heard hreach
      have hpart_f : part f 22 16 = own := by
        rw [hf, List.append_assoc, List.append_assoc,
          part_append_right (by simp [ether, hmac6, hme6, Wire.length_beBytes] :
            (ether mac me 0x86dd).length = 14) (by decide)]
        exact header6_src_part 0 msg.length 255 hown16
      have hown_eq : own = src := by rw [← hpart_f, ← hfeq, nsFromSrc_part22 hsrc_len]
      subst hown_eq
      rcases hsrc_forbid with rfl | hnot_own
      · have hut : v.underTest 0 own0 = true := by
          unfold View.underTest
          rw [failed]; simp only [List.contains_nil, Bool.not_false, Bool.true_and]
          rcases uot with hu | ⟨o, ht⟩
          · by_cases hany : (v.tested.any fun t => t.1 == 0 && t.2.1 == own0) = true
            · simp only [hany, ↓reduceIte]
              obtain ⟨t, htm, htb⟩ := List.any_eq_true.1 hany
              exact List.any_eq_true.2 ⟨t, htm, by simp [htb, View.ms, msOf, now, zero, tzero t htm]⟩
            · simp [hany, hu]
          · have hany : (v.tested.any fun t => t.1 == 0 && t.2.1 == own0) = true :=
              List.any_eq_true.2 ⟨(0, own0, 0, o), ht, by simp⟩
            simp only [hany, ↓reduceIte]
            exact List.any_eq_true.2 ⟨(0, own0, 0, o), ht, by simp [View.ms, msOf, now, zero]⟩
        rw [hut] at usable; cases usable.2
      · simp [View.own, ports, mixed6, eth6, addr6, octetsOf] at mine
        exact hnot_own (by simpa [own0] using mine)
  | @packet mid before rest new k _ held_eq step =>
    have kmem : k ∈ v.held := by simp [held_eq]
    have hk := held k kmem
    have hp0 : mid.ports = v.ports ∧ mid.now = v.now ∧ mid.coming = v.coming ∧ mid.heard = v.heard ∧
        mid.owed = v.owed ∧ mid.failed = v.failed ∧ mid.untested = v.untested ∧ mid.tested = v.tested := by
      cases step <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hports, hnow, hcoming, hheard, howed, hfailed, hunt, htest⟩ := hp0
    have hsrc16 : (source k.octets).length = 16 := by
      have := hk.2.1; simp only [source, ite_eq_right hk.1, part, List.length_take, List.length_drop]; omega
    have hnew : ∀ x ∈ new, NotNs6 x.octets := by
      cases step with
      | received _ shows answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer, shows.changed] at written; exact List.forall_mem_singleton.2 (written ▸ hk)
      | routed _ shows _ _ answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer.1, shows.changed] at written; exact List.forall_mem_singleton.2 (written ▸ hk)
      | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
      | drops | hands | cantReceive | cantRoute => simp
      | tells _ error =>
        obtain ⟨me, type, code, rest', quote, message, own, _, error⟩ := error
        rw [ite_eq_right hk.1] at error
        obtain ⟨kind, ⟨sum, _, rfl, _⟩, _, rfl⟩ := error
        refine List.forall_mem_singleton.2 ?_
        dsimp only [Kept.message]
        rw [List.append_assoc [Wire.byte type, Wire.byte code], List.append_assoc [Wire.byte type, Wire.byte code]]
        cases kind with
        | noRoute | noLink | rejected | staysOnLink | noAnswer | noSource | tooBig | outOfHops =>
          exact notNs6_header6 (by decide) (by decide) (own.1.trans hsrc16) hsrc16 (by decide)
      | replies _ _ reply =>
        obtain ⟨me, message, _, hme, reply⟩ := reply
        rw [ite_eq_right hk.1] at reply
        obtain ⟨_, _, ⟨sum, _, rfl, _⟩, rfl⟩ := reply
        refine List.forall_mem_singleton.2 ?_
        dsimp only [Kept.message]
        rw [List.append_assoc [Wire.byte 129, Wire.byte 0], List.append_assoc [Wire.byte 129, Wire.byte 0]]
        exact notNs6_header6 (Nat.mod_lt _ (by decide)) (by decide) (hme.trans hsrc16) hsrc16 (by decide)
      | @waits octets _ _ _ redirect _ leaves better =>
        simp only [List.mem_cons, List.mem_map, Option.mem_toList]
        rintro _ (rfl | ⟨o, ho, rfl⟩)
        · unfold View.Leaves at leaves
          split at leaves
          · obtain ⟨_, hll⟩ := leaves.2
            exact notNs6_hopLess hk hll
          · exact leaves ▸ hk
        · obtain ⟨_, me, _, _, _, _, _, own, _, _, _, _, red⟩ := better o ho
          rw [ite_eq_right hk.1] at red
          obtain ⟨_, _, ⟨sum, _, rfl, _⟩, _, rfl⟩ := red
          dsimp only [Kept.message]
          rw [List.append_assoc [Wire.byte 137, Wire.byte 0], List.append_assoc [Wire.byte 137, Wire.byte 0]]
          exact notNs6_header6 (by decide) (by decide) (own.1.trans hsrc16) hsrc16 (by decide)
      | looks _ _ _ => exact List.forall_mem_singleton.2 hk
      | sends _ _ _ _ _ _ => simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact hk
    refine ⟨⟨hports ▸ ports, hnow ▸ now, hcoming ▸ coming, hheard ▸ heard, howed ▸ owed,
      hfailed ▸ failed, hunt ▸ htest ▸ uot, htest ▸ tzero, fun x hx => ?_⟩, ?_⟩
    · simp only [List.mem_append] at hx
      rcases hx with (h | h) | h
      · exact held x (by rw [held_eq]; simp [h])
      · exact hnew x h
      · exact held x (by rw [held_eq]; simp [h])
    · cases step with
      | received | routed | notReceived | notRouted | cantReceive | cantRoute | drops | tells | replies | waits | looks => exact List.not_mem_nil
      | hands => simp
      | @sends _ _ _ _ _ pktOut f _ _ _ _ _ _ _ _ piece frame =>
        simp only [List.mem_singleton, Sent.frame.injEq]
        rintro ⟨hp0, hfeq⟩
        have hbody : pktOut = k.octets := by
          cases piece with
          | whole => rfl
          | last h4 | cut h4 => exact absurd h4 hk.1
        subst hbody
        obtain ⟨set', hat', hmed_f | ⟨me, mac, hst, hreach, hf⟩⟩ := frame
        · unfold View.At at hat'; rw [ports, ← hp0] at hat'; simp [mixed6] at hat'; subst hat'; cases hmed_f.1
        · have hme6 : me.length = 6 := by obtain ⟨_, own', _, rfl⟩ := hst; exact own'.property
          have hmac6 := reaches_mac_len6 heard (hp0 ▸ hreach)
          have h14 : (ether mac me (if IsV4 k.octets then 0x0800 else 0x86dd)).length = 14 := by
            simp [ether, hmac6, hme6, Wire.length_beBytes]
          have hb20 : byte f 20 = byte k.octets 6 := by
            rw [hf, List.append_assoc, byte_append_right h14 (by decide), byte, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by have := hk.2.1; omega)]; rfl
          have hb54 : byte f 54 = byte k.octets 40 := by
            rw [hf, List.append_assoc, byte_append_right h14 (by decide)]
            by_cases h41 : 40 < k.octets.length
            · rw [byte, List.getD_eq_getElem?_getD, List.getElem?_append_left h41]; rfl
            · have hk40 : k.octets.length = 40 := by have := hk.2.1; omega
              have hpad0 : byte f 54 = 0 := by
                rw [hf, List.append_assoc, byte_append_right h14 (by decide),
                  byte_append_right hk40 (by decide), padding, byte, List.getD_eq_getElem?_getD]
                simp [List.getElem?_replicate]; split <;> rfl
              rw [← hfeq] at hpad0
              exact absurd (hpad0.symm.trans (nsFromSrc_byte54 hsrc_len)) (by decide)
          rw [← hfeq] at hb20 hb54
          exact hk.2.2 (hb20.symm.trans (nsFromSrc_byte20 src)) (hb54.symm.trans (nsFromSrc_byte54 hsrc_len))

private theorem solicitsWithSource_refused {src : Octets}
    (hsrc_len : src.length = 16) (hsrc0 : byte src 0 = 0x20)
    (hsrc_forbid : src = own0 ∨ src ∉ [own0]) :
    ¬ Contained asRouted (solicitsWithSource random src) := refused (program := ()) fun all => by
  obtain ⟨_, ⟨sent, seen, _, moves, _⟩, _⟩ := split all
  have start : SolicitInv random (View.begin (.start (mixed6 random) [] ())
      (polled [(1#usize, pkt6)] [(0#usize, nsFromSrc src)]).2 (.poll zero (D := Unit))) := by
    refine ⟨by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
      fun p => ?_, by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, zero],
      Or.inl (by simp [View.begin, View.at, View.start, zero, mixed6, eth6, addr6, octetsOf, own0]),
      by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, zero]⟩
    by_cases hp : p = 1
    · right; exact ⟨hp, by simp [View.begin, View.at, View.start, zero, polled, at_]⟩
    · left; simp [View.begin, View.at, View.start, zero, polled, at_, hp]
  have hkeep := moves_keep (fine := fun s => s ≠ .frame 0 (nsFromSrc src)) (fun inv move => by
    have ⟨next, hnot⟩ := SolicitInv.move random hsrc_len hsrc0 hsrc_forbid inv move
    exact ⟨next, fun s hs heq => hnot (heq ▸ hs)⟩) moves start
  exact hkeep.2 _ (sent_of_seen (seen 0) (f := nsFromSrc src) (by simp [polled, at_])) rfl

/-- **Containment refuses a router that sends a Neighbor Solicitation from a tentative own IPv6 address.** -/
theorem solicitsFromTentative_refused : ¬ Contained asRouted (solicitsWithSource random own0) :=
  solicitsWithSource_refused random (by decide) (by decide) (Or.inl rfl)

/-- **Containment refuses a router that sends a Neighbor Solicitation from its Subnet-Router anycast address.** -/
theorem solicitsFromAnycast_refused :
    ¬ Contained asRouted (solicitsWithSource random (subnetAnycast own0 64)) :=
  solicitsWithSource_refused random (by decide) (by decide) (Or.inr (by decide))

end RouterAccept.Planted

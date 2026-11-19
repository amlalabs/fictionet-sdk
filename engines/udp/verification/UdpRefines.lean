import FictionetEngineUdp
import Library
import Table
import UdpEngineSpec

/-! # The translated UDP engine against its spec

Theorems about the Aeneas translation of `engines/udp/src/lib.rs` and the
spec in `Spec.lean` (namespace `UdpSpec`), used as written. One theorem per
translated function; a caller's proof uses its callees' theorems.

The glue below is conversion only: the engine's addresses, endpoints and
messages as the spec's values. Bytes the caller owns (`B`) are read through
`bytes : B → List UInt8`, the meaning of the caller's `AsRef<[u8]>`.

Proved here so far: the address and endpoint tests (`is_v4_spec`,
`same_spec`, `same_family_spec`, `is_group_spec`, `binding_same_spec`,
`overlaps_spec`), the command room (`user_room_spec`), and two whole
transitions of the spec, for every state: `drainAnswer` (`answer_next_refines`)
and `drainIp` (`ip_next_refines`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp

namespace UdpRefines

/-! ## Glue: the engine's values as the spec's -/

/-- Octet `n mod 256`. -/
def oct (n : Nat) : UdpSpec.Octet := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

/-- The last `k` octets of `a` in network order, most significant first. -/
def octs : Nat → Nat → List UdpSpec.Octet
  | 0, _ => []
  | k + 1, a => octs k (a / 256) ++ [oct a]

/-- The number a list of octets writes in network order. -/
def be (l : List UdpSpec.Octet) : Nat := l.foldl (fun acc o => acc * 256 + o.val) 0

theorem be_append_one (l : List UdpSpec.Octet) (o : UdpSpec.Octet) :
    be (l ++ [o]) = be l * 256 + o.val := by
  simp [be, List.foldl_append]

theorem be_octs (k a : Nat) : be (octs k a) = a % 256 ^ k := by
  induction k generalizing a with
  | zero => simp [octs, be, Nat.mod_one]
  | succ k ih =>
    rw [octs, be_append_one, ih, oct, pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    ring

theorem length_octs (k a : Nat) : (octs k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [octs, ih]

/-- Octets of numbers below `256 ^ k` tell the numbers apart. -/
theorem octs_inj (k a b : Nat) (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (h : octs k a = octs k b) : a = b := by
  have := congrArg be h
  rwa [be_octs, be_octs, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

def addr : Address → UdpSpec.Address
  | .V4 a => .v4 (octs 4 a.val) (length_octs 4 _)
  | .V6 a => .v6 (octs 16 a.val) (length_octs 16 _)

def port (p : U16) : UdpSpec.Word := ⟨p.val, by have := p.hmax; scalar_tac⟩

def binding (b : Binding) : UdpSpec.Binding := ⟨b.address.map addr, port b.port⟩

theorem addr_inj (a b : Address) (h : addr a = addr b) : a = b := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [addr, UdpSpec.Address.v4.injEq] at h
      have := octs_inj 4 x.val y.val (by have := x.hmax; scalar_tac) (by have := y.hmax; scalar_tac) h
      rw [UScalar.eq_of_val_eq this]
    | V6 y => simp [addr] at h
  | V6 x =>
    cases b with
    | V4 y => simp [addr] at h
    | V6 y =>
      simp only [addr, UdpSpec.Address.v6.injEq] at h
      have := octs_inj 16 x.val y.val (by have := x.hmax; scalar_tac) (by have := y.hmax; scalar_tac) h
      rw [UScalar.eq_of_val_eq this]

#print axioms addr_inj

/-! ## Addresses and endpoints -/

theorem is_v4_spec (a : Address) : Address.is_v4 a = ok (addr a).isV4 := by
  cases a <;> rfl

theorem same_spec (a b : Address) : Address.same a b = ok (decide (addr a = addr b)) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      rw [show decide (addr (.V4 x) = addr (.V4 y)) = decide (x = y) from
        decide_eq_decide.mpr ⟨fun h => by cases addr_inj _ _ h; rfl, fun h => h ▸ rfl⟩]
      rfl
    | V6 y =>
      have hf : decide (addr (.V4 x) = addr (.V6 y)) = false :=
        decide_eq_false (fun h => by unfold addr at h; exact UdpSpec.Address.noConfusion h)
      rw [hf]; rfl
  | V6 x =>
    cases b with
    | V4 y =>
      have hf : decide (addr (.V6 x) = addr (.V4 y)) = false :=
        decide_eq_false (fun h => by unfold addr at h; exact UdpSpec.Address.noConfusion h)
      rw [hf]; rfl
    | V6 y =>
      rw [show decide (addr (.V6 x) = addr (.V6 y)) = decide (x = y) from
        decide_eq_decide.mpr ⟨fun h => by cases addr_inj _ _ h; rfl, fun h => h ▸ rfl⟩]
      rfl

theorem same_family_spec (a b : Address) :
    same_family a b = ok (UdpSpec.sameFamily (addr a) (addr b)) := by
  simp only [same_family, is_v4_spec, bind_ok, UdpSpec.sameFamily]
  cases (addr a).isV4 <;> cases (addr b).isV4 <;> rfl

theorem shr_val {ty} (x : UScalar ty) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < ty.numBits) :
    ∃ z, (x >>> k) = ok z ∧ z.val = x.val / 2 ^ k.toNat := by
  obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_IScalar_spec x k h0 h1)
  exact ⟨z, hz, by rw [hzv, Nat.shiftRight_eq_div_pow]⟩

/-- A multicast or limited-broadcast address, as the spec's
`groupDestination` (RFC 1122 3.2.1.3, RFC 4291 2.7). -/
theorem is_group_spec (a : Address) :
    Address.is_group a = ok (UdpSpec.groupDestination (addr a)) := by
  cases a with
  | V4 x =>
    have hx : x.val < 2 ^ 32 := by have := x.hmax; scalar_tac
    obtain ⟨z, hz, hzv⟩ := shr_val x 28#i32 (by decide) (by decide)
    replace hzv : z.val = x.val / 2 ^ 28 := by rw [hzv]; rfl
    have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    have lhs : (if z = 14#u32 then ok true else ok (decide (x = core.num.U32.MAX))) =
        (ok (decide (x.val / 2 ^ 28 = 14 ∨ x.val = 2 ^ 32 - 1)) : Result Bool) := by
      by_cases h : x.val / 2 ^ 28 = 14
      · have e : z = 14#u32 := UScalar.eq_of_val_eq (by rw [hzv, h]; rfl)
        simp only [e, ↓reduceIte]
        congr 1; symm
        exact decide_eq_true (Or.inl h)
      · have e : z ≠ 14#u32 := by
          intro e; apply h; rw [← hzv, e]; rfl
        have e1 : (x = core.num.U32.MAX) ↔ x.val = 2 ^ 32 - 1 := by
          rw [← hmax]; exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        simp only [e, ↓reduceIte, h, false_or]
        congr 1
        exact decide_eq_decide.mpr e1
    simp only [Address.is_group, hz, bind_ok, lhs]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [addr, UdpSpec.groupDestination, octs, List.nil_append, List.cons_append,
      List.head?_cons, oct, List.all_cons, List.all_nil, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, Bool.and_true]
    constructor <;> intro h <;> omega
  | V6 x =>
    have hx : x.val < 2 ^ 128 := by have := x.hmax; scalar_tac
    obtain ⟨z, hz, hzv⟩ := shr_val x 120#i32 (by decide) (by decide)
    replace hzv : z.val = x.val / 2 ^ 120 := by rw [hzv]; rfl
    have lhs : (ok (decide (z = 255#u128)) : Result Bool) = ok (decide (x.val / 2 ^ 120 = 255)) := by
      congr 1
      exact decide_eq_decide.mpr ⟨fun h => by rw [← hzv, h]; rfl,
        fun h => UScalar.eq_of_val_eq (by rw [hzv, h]; rfl)⟩
    simp only [Address.is_group, hz, bind_ok, lhs]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [addr, UdpSpec.groupDestination, octs, List.nil_append, List.cons_append,
      List.head?_cons, oct, decide_eq_true_eq, beq_iff_eq]
    constructor <;> intro h <;> omega

theorem binding_eq_iff (a b : Binding) : binding a = binding b ↔ a = b := by
  constructor
  · intro h
    simp only [binding, UdpSpec.Binding.mk.injEq, port, Fin.mk.injEq] at h
    obtain ⟨ha, hp⟩ := h
    have hp' : a.port = b.port := UScalar.eq_of_val_eq hp
    have ha' : a.address = b.address := by
      cases hx : a.address <;> cases hy : b.address <;> rw [hx, hy] at ha <;> simp at ha
      exact congrArg some (addr_inj _ _ ha)
    cases a; cases b; simp_all
  · intro h; rw [h]

theorem binding_same_spec (a b : Binding) :
    Binding.same a b = ok (decide (binding a = binding b)) := by
  have hd : decide (binding a = binding b) = decide (a.port = b.port ∧
      (a.address.map addr = b.address.map addr)) := by
    apply decide_eq_decide.mpr
    simp only [binding, UdpSpec.Binding.mk.injEq, port, Fin.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨UScalar.eq_of_val_eq h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1 ▸ rfl⟩⟩
  rw [hd]
  rcases a with ⟨ax, ap⟩
  rcases b with ⟨bx, bp⟩
  unfold Binding.same
  by_cases hp : ap = bp
  · subst hp
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    cases ax <;> cases bx
    · simp
    · simp
    · simp
    · rename_i x y
      simp only [same_spec, Option.map_some]
      congr 1
      exact decide_eq_decide.mpr Option.some_inj.symm
  · have hne : (ap != bp) = true := by simp [hp]
    simp [hne, hp]

/-- Two endpoints overlap exactly as the spec's `overlap` says. -/
theorem overlaps_spec (a b : Binding) :
    Binding.overlaps a b = ok (UdpSpec.overlap (binding a) (binding b)) := by
  unfold Binding.overlaps
  have hport : (port a.port == port b.port) = decide (a.port = b.port) := by
    simp only [port]
    exact decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq (Fin.mk.inj h), fun h => h ▸ rfl⟩
  simp only [UdpSpec.overlap, binding, hport]
  rcases a with ⟨ax, ap⟩
  rcases b with ⟨bx, bp⟩
  by_cases hp : ap = bp
  · subst hp
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and]
    cases ax <;> cases bx
    · rfl
    · rfl
    · rfl
    · rename_i x y
      simp only [same_spec, Option.map_some, Option.isNone_some, Bool.false_or]
      congr 1
  · have hne : (ap != bp) = true := by simp [hp]
    simp [hne, hp]

/-! ## Messages -/

def octet (b : U8) : UdpSpec.Octet := ⟨b.val, by have := b.hmax; scalar_tac⟩

def advice (a : Advice) : UdpSpec.Advice :=
  ⟨a.positive, addr a.local_address, addr a.remote, octet a.tos⟩

section Messages

variable {B : Type} (bytes : B → List UdpSpec.Octet)

def datagram (d : Datagram B) : UdpSpec.Datagram :=
  { source := addr d.source, destination := addr d.destination,
    specificDestination := addr d.specific_destination, bytes := bytes d.bytes,
    options := bytes d.options, tos := octet d.tos, replyAllowed := d.reply_allowed,
    directedBroadcast := d.directed_broadcast }

/-- The UDP datagram an outgoing send carries is its header and its data. -/
def outgoing (o : Outgoing B) : UdpSpec.Outgoing :=
  { source := addr o.source, destination := addr o.destination,
    bytes := o.header.val.map octet ++ bytes o.payload, options := bytes o.options,
    ttl := o.ttl.map octet, tos := o.tos.map octet,
    dontFragment := o.dont_fragment }

def request : Request B → UdpSpec.Request
  | .Send o => .send (outgoing bytes o)
  | .Advise a => .advise (advice a)

def verdict : Verdict B → UdpSpec.Verdict
  | .PortUnreachable d => .portUnreachable (datagram bytes d)
  | .Release => .release

def ipOutput : IpOutput B → UdpSpec.IpOutput
  | .Send o => .send (outgoing bytes o)
  | .Advise a => .advise (advice a)
  | .PortUnreachable d => .portUnreachable (datagram bytes d)
  | .Release => .release

end Messages

/-! ## The command room and the two drains -/

theorem user_room_spec {P B : Type} {N M : Usize} (ip : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) :
    Udp.user_room ip asRef s = ok (s.pending.isNone && s.answer.isNone) := by
  unfold Udp.user_room
  cases s.pending <;> cases s.answer <;> rfl

theorem ip_room_spec {P B : Type} {N M : Usize} (ip : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) :
    Udp.ip_room ip asRef s = ok s.verdict.isNone := by
  unfold Udp.ip_room
  cases s.verdict <;> rfl

/-- `drainAnswer`: the answer waiting is given, and none waits after. -/
theorem answer_next_spec {P B : Type} {N M : Usize} (s : Udp P B N M) :
    Udp.Insts.Fictionet_coreSourceAnswer.next s = ok (s.answer, { s with answer := none }) := by
  rfl

/-- What the engine has for IP, as the spec state holds it: the waiting
request, the waiting verdict, and whose turn it is. -/
def IpRel {P B : Type} {N M : Usize} (bytes : B → List UdpSpec.Octet) (s : Udp P B N M)
    (a : UdpSpec.State) : Prop :=
  s.pending.map (request bytes) = a.pending ∧ s.verdict.map (verdict bytes) = a.verdict ∧
    s.verdict_turn = (a.ipTurn == .verdict)

/-- `drainIp`, for every state: the engine gives IP what the spec's
`ipOutput` gives, and is left as the spec is left. Only the waiting
request, the waiting verdict and the turn change. -/
theorem ip_next_refines {P B : Type} {N M : Usize} (bytes : B → List UdpSpec.Octet)
    (s : Udp P B N M) (a : UdpSpec.State) (h : IpRel bytes s a) :
    ∃ o s', Udp.Insts.Fictionet_coreSourceIpOutput.next s = ok (o, s') ∧
      o.map (ipOutput bytes) = (UdpSpec.ipOutput a).1 ∧
      IpRel bytes s' (UdpSpec.ipOutput a).2 ∧
      s' = { s with pending := s'.pending, verdict := s'.verdict,
                    verdict_turn := s'.verdict_turn } := by
  obtain ⟨hp, hr, ht⟩ := h
  rcases s with ⟨ip, config, bindings, inboxes, answer, pending, v, turn, drops⟩
  simp only at hp hr ht
  rcases a with ⟨addresses, ips, bound, cap, inbox, rb, rcap, eph, ru, rc, ans, apending, averdict,
    aturn, adrops⟩
  simp only at hp hr ht
  subst hp hr
  rcases pending with _ | (o | adv) <;> rcases v with _ | (r | _) <;> cases turn <;> cases aturn <;>
    simp at ht
  all_goals exact ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

/-! ## Demultiplexing -/

/-- The keys of the binding table are the spec's bound endpoints, each in
one row. -/
def BoundRel {N : Usize} (t : fictionet_core.table.Table Binding Counts N)
    (bound : List UdpSpec.Binding) : Prop :=
  (∀ b, (∃ i, ∃ h : i < t.rows.val.length, TableProofs.keyOf t.rows.val[i] = some b) ↔
    binding b ∈ bound) ∧ TableProofs.Distinct t.rows.val ∧ ∀ x ∈ bound, ∃ k, binding k = x

theorem exact_pure (w : Binding) :
    TableProofs.Pure Exact.Insts.Fictionet_coreTableMatchesBinding w
      (fun k => decide (binding k = binding w)) := by
  intro k
  exact binding_same_spec k w

/-- The search for an exact endpoint finds the row whose key it is, if any. -/
theorem find_exact {N : Usize} (t : fictionet_core.table.Table Binding Counts N)
    (w : Binding) :
    ∃ r, fictionet_core.table.Table.find Exact.Insts.Fictionet_coreTableMatchesBinding t w = ok r ∧
      (∀ i, r = some i → ∃ (h : i.val < t.rows.val.length),
        TableProofs.keyOf t.rows.val[i.val] = some w) ∧
      (r = none → ∀ i (h : i < t.rows.val.length), TableProofs.keyOf t.rows.val[i] ≠ some w) := by
  obtain ⟨r, hr, hrv⟩ := TableProofs.find_spec _ t w _ (exact_pure w)
  refine ⟨r, hr, fun i hi => ?_, fun hn => ?_⟩
  · subst hi
    have hf : t.rows.val.findIdx? (TableProofs.hit (fun k => decide (binding k = binding w))) =
        some i.val := by rw [← hrv]; rfl
    obtain ⟨hl, hh, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    refine ⟨hl, ?_⟩
    rw [TableProofs.hit_eq] at hh
    cases hk : TableProofs.keyOf t.rows.val[i.val] with
    | none => rw [hk] at hh; simp at hh
    | some k =>
      rw [hk] at hh
      simp only [Option.any_some, decide_eq_true_eq, binding_eq_iff] at hh
      rw [hh]
  · subst hn
    have hf : t.rows.val.findIdx? (TableProofs.hit (fun k => decide (binding k = binding w))) =
        none := by rw [← hrv]; rfl
    intro i h he
    rw [List.findIdx?_eq_none_iff] at hf
    have := hf t.rows.val[i] (List.getElem_mem h)
    rw [TableProofs.hit_eq, he] at this
    simp at this

theorem find?_unique {α : Type} [DecidableEq α] (l : List α) (c : α) (pred : α → Bool)
    (hp : ∀ b, pred b = true ↔ b = c) : l.find? pred = if c ∈ l then some c else none := by
  split
  · rename_i hc
    cases h : l.find? pred with
    | none =>
      have := List.find?_eq_none.mp h c hc
      rw [(hp c).mpr rfl] at this; simp at this
    | some x => rw [(hp x).mp (List.find?_some h)]
  · rename_i hc
    cases h : l.find? pred with
    | none => rfl
    | some x =>
      have hx := List.mem_of_find?_eq_some h
      rw [(hp x).mp (List.find?_some h)] at hx
      exact absurd hx hc

/-- The binding the table holds in row `r`, as the spec's. -/
def rowBinding {N : Usize} (t : fictionet_core.table.Table Binding Counts N)
    (r : Option Usize) : Option UdpSpec.Binding :=
  (r.bind (fun i => (t.rows.val[i.val]?).bind TableProofs.keyOf)).map binding

theorem rowBinding_found {N : Usize}
    (t : fictionet_core.table.Table Binding Counts N) (w : Binding) (bound : List UdpSpec.Binding)
    (hrel : BoundRel t bound) (r : Option Usize)
    (hs : ∀ i, r = some i → ∃ (h : i.val < t.rows.val.length),
      TableProofs.keyOf t.rows.val[i.val] = some w)
    (hn : r = none → ∀ i (h : i < t.rows.val.length), TableProofs.keyOf t.rows.val[i] ≠ some w) :
    rowBinding t r = if binding w ∈ bound then some (binding w) else none := by
  cases r with
  | some i =>
    obtain ⟨h, hk⟩ := hs i rfl
    have hm : binding w ∈ bound := (hrel.1 w).mp ⟨i.val, h, hk⟩
    simp [rowBinding, List.getElem?_eq_getElem h, hk, hm]
  | none =>
    have hm : binding w ∉ bound := by
      intro hm
      obtain ⟨i, h, hk⟩ := (hrel.1 w).mpr hm
      exact hn rfl i h hk
    simp [rowBinding, hm]

/-- Demultiplexing, as the spec's `lookup` (RFC 768 Fields): the exact
endpoint first, then the wildcard on the port. -/
theorem lookup_refines {P B : Type} {N M : Usize} (ip : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (hrel : BoundRel s.bindings a.bound) (address : Address) (p : U16) :
    ∃ r, Udp.lookup ip asRef s address p = ok r ∧
      rowBinding s.bindings r = UdpSpec.lookup a (addr address) p.val ∧
      ∀ i, r = some i → ∃ (hi : i.val < s.bindings.rows.val.length) (k : Binding),
        TableProofs.keyOf s.bindings.rows.val[i.val] = some k := by
  have hexact : ∀ b : UdpSpec.Binding, (b.address == some (addr address) && b.port.val == p.val)
      = true ↔ b = binding ⟨some address, p⟩ := by
    intro b
    rcases b with ⟨ba, bp⟩
    simp only [Bool.and_eq_true, beq_iff_eq, binding, port, Option.map_some,
      UdpSpec.Binding.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Fin.ext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩
  have hwild : ∀ b : UdpSpec.Binding, (b.address.isNone && b.port.val == p.val)
      = true ↔ b = binding ⟨none, p⟩ := by
    intro b
    rcases b with ⟨ba, bp⟩
    simp only [Bool.and_eq_true, beq_iff_eq, binding, port, Option.map_none,
      UdpSpec.Binding.mk.injEq, Option.isNone_iff_eq_none]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Fin.ext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩
  unfold Udp.lookup UdpSpec.lookup
  rw [find?_unique _ _ _ hexact, find?_unique _ _ _ hwild]
  obtain ⟨r1, hr1, hs1, hn1⟩ := find_exact s.bindings ⟨some address, p⟩
  obtain ⟨r2, hr2, hs2, hn2⟩ := find_exact s.bindings ⟨none, p⟩
  have e1 := rowBinding_found s.bindings _ a.bound hrel r1 hs1 hn1
  have e2 := rowBinding_found s.bindings _ a.bound hrel r2 hs2 hn2
  simp only [hr1, bind_ok]
  cases r1 with
  | some i =>
    obtain ⟨h, hk⟩ := hs1 i rfl
    have hm : binding ⟨some address, p⟩ ∈ a.bound := (hrel.1 _).mp ⟨i.val, h, hk⟩
    refine ⟨some i, rfl, ?_, fun j hj => ?_⟩
    · rw [e1]
      simp [hm]
    · cases hj; exact ⟨h, _, hk⟩
  | none =>
    refine ⟨r2, hr2, ?_, fun j hj => ?_⟩
    swap
    · obtain ⟨h, hk⟩ := hs2 j hj; exact ⟨h, _, hk⟩
    rw [e2]
    have : binding ⟨some address, p⟩ ∉ a.bound := by
      intro hm
      obtain ⟨i, h, hk⟩ := (hrel.1 _).mpr hm
      exact hn1 rfl i h hk
    simp [this]

#print axioms is_group_spec
#print axioms overlaps_spec
#print axioms ip_next_refines
#print axioms lookup_refines

end UdpRefines

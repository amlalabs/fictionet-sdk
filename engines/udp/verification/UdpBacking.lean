import Engine

/-! # The storage the engine keeps alive

A delivery holds the buffer handles IP gave it, whole, and names its data by
a span: a datagram keeps its IP payload and its options, an ICMP report its
options, the original header and the quote. A handle keeps its whole
allocation alive, which can be much more than the octets it shows (a short
range of a large block, a `Vec` with spare capacity). So the octets the
spec charges (`UdpSpec.used`: the UDP Length) bound neither the octets the
handle shows nor the storage it pins.

`backing b` is the storage handle `b` keeps alive. The world chooses the
allocator, and with it a law: every handle of its type keeps at most `limit`
octets alive (`HandleLaw`; a pool of fixed blocks of `limit` octets meets it,
`Block`). Under that law `retained_bound` bounds all storage the translated
engine keeps alive, in every state: every slot of every row's queue, the
datagram a waiting Port Unreachable request names and the send waiting for IP.
A backing shared by several handles is counted once per handle, so the
bound is conservative. The descriptors themselves (the table, the `N`
queues of `M` slots, the counts) are fixed by the types.

The receive budget is unchanged: it still charges the UDP Length
(`UdpSpec.used`), and a datagram is still refused only when that charge
does not fit (RFC 1122 4.1.1). The Rust test
`the_receive_budget_counts_the_udp_length_and_the_block_moves_whole` runs a
datagram whose UDP Length (60), visible octets (100) and block (2048) all
differ. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpBacking

variable {P B : Type} {N M : Usize}

/-- The buffer handles a delivery holds. -/
def deliveryHandles : Delivery B → List B
  | .Datagram r => [r.bytes, r.options]
  | .IcmpError e => [e.error.options, e.error.original_header, e.error.quoted]

/-- The buffer handles of a datagram a Port Unreachable request names. -/
def datagramHandles (p : Datagram B) : List B := [p.bytes, p.options]

/-- The buffer handles of a verdict waiting for IP. -/
def verdictHandles : Verdict B → List B
  | .PortUnreachable p => datagramHandles p
  | .Release => []

/-- The buffer handles of a request waiting for IP. -/
def requestHandles : Request B → List B
  | .Send o => [o.payload, o.options]
  | .Advise _ => []

/-- The handles one queue slot holds. -/
def slotHandles : Option (Delivery B) → List B
  | some d => deliveryHandles d
  | none => []

/-- Every buffer handle the engine holds: whatever any slot of any row's
queue holds, the datagram a waiting verdict names and the waiting request. -/
def handles (s : Udp P B N M) : List B :=
  s.inboxes.val.flatMap (fun q => q.slots.val.flatMap slotHandles) ++
    (match s.verdict with | some v => verdictHandles v | none => []) ++
    (match s.pending with | some r => requestHandles r | none => [])

/-- The storage the engine keeps alive, each handle's backing counted once
per handle. -/
def retained (backing : B → Nat) (s : Udp P B N M) : Nat := ((handles s).map backing).sum

/-- The allocator's law: every handle of type `B` keeps at most `limit`
octets of storage alive. -/
def HandleLaw (backing : B → Nat) (limit : Nat) : Prop := ∀ b, backing b ≤ limit

theorem slotHandles_length (o : Option (Delivery B)) : (slotHandles o).length ≤ 3 := by
  rcases o with _ | (r | e) <;> simp [slotHandles, deliveryHandles]

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- The engine holds at most three handles per queue slot, `N` queues of
`M` slots, and two handles each for the waiting verdict and request. -/
theorem handles_length (s : Udp P B N M) :
    (handles s).length ≤ 3 * (N.val * M.val) + 4 := by
  have hq : ∀ q ∈ s.inboxes.val,
      (q.slots.val.flatMap slotHandles).length ≤ M.val * 3 := by
    intro q _
    have := flatMap_length_le q.slots.val slotHandles 3 (fun o _ => slotHandles_length o)
    rwa [q.slots.property] at this
  have hall := flatMap_length_le s.inboxes.val _ _ hq
  rw [s.inboxes.property] at hall
  have hr : (match s.verdict with | some v => verdictHandles v | none => []).length ≤ 2 := by
    rcases s.verdict with _ | (p | _) <;> simp [verdictHandles, datagramHandles]
  have hp : (match s.pending with | some r => requestHandles r | none => []).length ≤ 2 := by
    rcases s.pending with _ | (o | a) <;> simp [requestHandles]
  simp only [handles, List.length_append]
  have : N.val * (M.val * 3) = 3 * (N.val * M.val) := by ring
  omega

theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (m : Nat) (h : ∀ x ∈ l, f x ≤ m) :
    (l.map f).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Memory bound on backing storage. Under the allocator's law, every state
of the translated engine keeps at most `(3 * N * M + 4) * limit` octets of
storage alive through the handles it holds: whatever peers send, however
small the spans a delivery shows. -/
theorem retained_bound (backing : B → Nat) (limit : Nat) (law : HandleLaw backing limit)
    (s : Udp P B N M) : retained backing s ≤ (3 * (N.val * M.val) + 4) * limit :=
  (sum_map_le _ backing limit (fun b _ => law b)).trans
    (Nat.mul_le_mul_right _ (handles_length s))

/-! ## A pool of fixed blocks -/

/-- A handle from a pool of fixed blocks of `size` octets, as world code
hands one up: it shows its first octets, at most the block, and keeps its
whole block alive. -/
structure Block (size : Nat) where
  octets : Slice U8
  fits : octets.val.length ≤ size

/-- `AsRef<[u8]>` for a block: the octets it shows. -/
def Block.asRef (size : Nat) : core.convert.AsRef (Block size) (Slice U8) :=
  { as_ref := fun b => ok b.octets }

/-- What a block shows. -/
def Block.bytes (size : Nat) (b : Block size) : List UdpSpec.Octet := b.octets.val.map octet

/-- A block keeps its whole block alive. -/
def Block.backing (size : Nat) (_ : Block size) : Nat := size

theorem Block.asRef_law (size : Nat) : AsRefLaw (Block.asRef size) (Block.bytes size) :=
  fun b => ⟨b.octets, rfl, rfl⟩

theorem Block.law (size : Nat) : HandleLaw (Block.backing size) size := fun _ => le_refl _

/-- The engine on pool blocks: every state, and so every state any schedule
of calls reaches (`UdpMachine.machine_refines` relates each to the spec over
`Block.asRef_law`), keeps at most `(3 * N * M + 4) * size` octets of blocks
alive. -/
theorem block_retained (size : Nat) (s : Udp P (Block size) N M) :
    retained (Block.backing size) s ≤ (3 * (N.val * M.val) + 4) * size :=
  retained_bound _ size (Block.law size) s

#print axioms retained_bound
#print axioms block_retained

end UdpBacking

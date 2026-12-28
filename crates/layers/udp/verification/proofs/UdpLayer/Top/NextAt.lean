import UdpLayer.Top.QueuedAt
import UdpLayer.Effect.First
import UdpLayer.Lemmas.QueueAt

/-! # The datagram a row sends next

It is the one behind those that wait for the layer below. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

/-- Row `i` holds the socket `sock`, whose queue `es` has the datagram `m` at index `k`. -/
structure UdpQueuedAt (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (i : Usize) (k : Nat) (sock : Socket M P)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) (m : Meta) : Prop where
  read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay
  get : es[k]? = some m

/-- It is the one the row sends next. -/
structure UdpNextAt (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (i : Usize) (k : Nat) (sock : Socket M P)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) (m : Meta) : Prop extends UdpQueuedAt mem s i k sock es met pay m where
  waiting : sock.waiting.val = k

/-- Row `i` sends the datagram at index `k` next. -/
def UdpSendsAt (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (i : Usize) (k : Nat) : Prop :=
  ∃ sock es met pay m, UdpNextAt mem s i k sock es met pay m

variable {mem : memory.Memory X M P R AD} {n : Usize} {s : Udp X M P R AD} {i : Usize} {k : Nat} {sock : Socket M P}
  {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}

/-- Its octets lie inside the storage. -/
theorem UdpQueuedAt.bound (at_ : UdpQueuedAt mem s i k sock es met pay m) : m.offset.val + m.len.val ≤ pay.val.length :=
  UdpRing.layout_bounds at_.view.layout (UdpQueue.run m) (List.mem_map_of_mem (List.mem_of_getElem? at_.get))

theorem UdpNextAt.place (next : UdpNextAt mem s i k sock es met pay m) : es[sock.waiting.val]? = some m :=
  next.waiting ▸ next.get

theorem UdpNextAt.first (next : UdpNextAt mem s i k sock es met pay m) : Udp.first mem s i = ok (some m) :=
  (first_effect mem s i (some m)).2 (.socket next.read (by rw [at_view _ _ _ _ next.view, next.place]))

/-- A row with a datagram that does not wait sends one next. -/
theorem _root_.UdpLayerRfc.QueuedAt.sends (queued : QueuedAt mem s.rows n i)
    (views : ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∃ k, UdpSendsAt mem s i k := by
  obtain ⟨_, sock, read, more⟩ := queued
  obtain ⟨es, met, pay, view⟩ := views sock read
  have here : sock.waiting.val < es.length := view.len ▸ more
  exact ⟨_, sock, es, met, pay, es[sock.waiting.val], ⟨read, view, List.getElem?_eq_getElem here⟩, rfl⟩

/-- A row that sends a datagram next has one that does not wait. -/
theorem UdpSendsAt.queued (sends : UdpSendsAt mem s i k) (inside : i.val < n.val) : QueuedAt mem s.rows n i := by
  obtain ⟨sock, _, _, _, _, next⟩ := sends
  exact ⟨inside, sock, next.read, by
    rw [UScalar.lt_equiv, next.view.len]; exact (List.getElem?_eq_some_iff.mp next.place).1⟩

end UdpLayerTop

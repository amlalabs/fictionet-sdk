import UdpLayer.Inv.Sim.Memory

/-! # The rows go on standing for the sockets of `rfc/udp`

`rfc/udp` knows a socket by the port it is bound to and the octets of its queues. So a step that keeps both keeps the
sockets (`SocketsAre.back`, `SocketsAre.written`), and rows may have their send queues from one table and all else from
another (`SocketsAre.with_sends`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t t' : R} {sockets : Udp.Host.Sockets}

local notation "rowOf" => mem.fictionet_corelayerRowsSelf_RowsSocketInst.row

/-- Each row is one that was there, bound as it was, on queues of the sizes they had. -/
theorem SocketsAre.back (are : SocketsAre mem t sockets)
    (back : ∀ {i new}, rowOf t' i = ok (some new) → ∃ old, rowOf t i = ok (some old) ∧ SameMemory mem old new ∧
      new.port = old.port ∧ portOfSock new = portOfSock old)
    (none_ : ∀ {i}, rowOf t' i = ok none → rowOf t i = ok none) : SocketsAre mem t' sockets where
  socket read :=
    have ⟨_, was, sizes, port, bound⟩ := back read
    have ⟨entry, at_, is⟩ := are.socket was
    ⟨entry, at_, is.same_ sizes port bound⟩
  none read := are.none (none_ read)

/-- One row was written so. -/
theorem SocketsAre.written (are : SocketsAre mem t sockets) {at_ : Usize} {old new : Socket M P}
    (was : rowOf t at_ = ok (some old)) (now_ : ∀ i, rowOf t' i = if i = at_ then ok (some new) else rowOf t i)
    (sizes : SameMemory mem old new) (port : new.port = old.port) (address : new.address = old.address)
    (remote : new.remote = old.remote) : SocketsAre mem t' sockets :=
  are.kept was now_ { sizes with port, address, remote }

/-- `t` has its send queues from `t₁` and all else from `t₂`. At each place both stand for queues of one size. -/
theorem SocketsAre.with_sends {t₁ t₂ : R} {sockets₁ : Udp.Host.Sockets} (sends : SocketsAre mem t₁ sockets₁)
    (rest : SocketsAre mem t₂ sockets) (sizes : sockets.map (·.toQueueSize) = sockets₁.map (·.toQueueSize))
    (back : ∀ {i new}, rowOf t i = ok (some new) → ∃ one two, rowOf t₁ i = ok (some one) ∧ rowOf t₂ i = ok (some two) ∧
      new.tx = one.tx ∧ new.rx = two.rx ∧ new.port = two.port ∧ portOfSock new = portOfSock two)
    (none_ : ∀ {i}, rowOf t i = ok none → rowOf t₂ i = ok none) : SocketsAre mem t sockets where
  socket {i new} read := by
    obtain ⟨one, two, read₁, read₂, tx, rx, port, bound⟩ := back read
    obtain ⟨entry₁, at₁, is₁⟩ := sends.socket read₁
    obtain ⟨entry, at_, is⟩ := rest.socket read₂
    have size := congrArg (·[i.val]?) sizes
    simp only [List.getElem?_map, at₁, at_, Option.map_some, Option.some.injEq] at size
    exact ⟨entry, at_, rx ▸ is.rx, tx ▸ size ▸ is₁.tx, by rw [port, bound]; exact is.port, is.least, port ▸ is.bound⟩
  none read := rest.none (none_ read)

end UdpLayerSim

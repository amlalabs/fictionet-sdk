import TlsEngineSpec

namespace TlsEngine

noncomputable section

/-- Receiving tickets beyond the configured cache limit does not allocate
state or consume entropy. A client is not required to retain a ticket
(RFC 8446 section 4.6.1). -/
theorem ignored_ticket_unchanged (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sender : Side) (ticket : NewSessionTicket)
    (full : cfg.ticketLimit ≤ c.ticketNonces.length) :
    applyMessage w k cfg c sender (.newSessionTicket ticket) = c := by
  simp only [applyMessage, Nat.not_lt.mpr full, ↓reduceIte]

/-- A peer update always changes the read epoch and resets the read
sequence number. This holds for both values of the finite application tag
and for either request_update value (RFC 8446 sections 4.6.3 and 7.2). -/
theorem peer_keyUpdate_changes_epoch (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (request : UInt8) (tag : Bool) (application : c.read.epoch = .application tag) :
    (applyMessage w k cfg c cfg.side.peer (.keyUpdate request)).read.epoch ≠ c.read.epoch ∧
    (applyMessage w k cfg c cfg.side.peer (.keyUpdate request)).read.sequence = 0 := by
  cases side : cfg.side <;> cases tag <;>
    simp [applyMessage, setTraffic, Side.peer, side, application]

/-- The sender changes only its own traffic key, and each adjacent update
has a distinct tag. No growing generation number is needed for this test. -/
theorem local_keyUpdate_changes_epoch (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (request : UInt8) (tag : Bool) (application : c.write.epoch = .application tag) :
    (applyMessage w k cfg c cfg.side (.keyUpdate request)).write.epoch ≠ c.write.epoch ∧
    (applyMessage w k cfg c cfg.side (.keyUpdate request)).write.sequence = 0 ∧
    (applyMessage w k cfg c cfg.side (.keyUpdate request)).read = c.read := by
  cases tag <;> simp [applyMessage, setTraffic, application]

#print axioms ignored_ticket_unchanged
#print axioms peer_keyUpdate_changes_epoch
#print axioms local_keyUpdate_changes_epoch

end

end TlsEngine

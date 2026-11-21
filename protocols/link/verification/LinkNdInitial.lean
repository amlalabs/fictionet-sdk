import LinkNdChecksum

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkNdInitial

def Ready {R : Type} (e : ndp.Envelope) (receiver : Option R) (s : ndp.Message R)
    (sending : Bool := false) : Prop :=
  s.envelope = e ∧ s.receiver = receiver ∧
    CodecMeaning.Holds s.sum (LinkNdChecksum.pseudoStart e) ∧
    s.total = 0#usize ∧ s.header = .RouterSolicitation ∧
    s.fixed = .Start ∧ s.header_done = false ∧ s.option = .Mtu 0#u32 ∧
    s.option_have = 0#usize ∧ s.option_size = 0#usize ∧ s.option_start = 0#usize ∧
    s.option_fields = .Ignore ∧
    s.out = none ∧ s.done = false ∧ s.ended = false ∧ s.sending = sending

def InitialResult {R : Type} (e : ndp.Envelope) (receiver : Option R) :
    core.result.Result (ndp.Message R) ndp.Error → Prop
  | .Err why => why = .HopLimit ∧ e.hop_limit ≠ 255#u8
  | .Ok parser => e.hop_limit = 255#u8 ∧ Ready e receiver parser

/-- Construction rejects precisely a bad hop limit; otherwise it retains
the receiver and establishes the streaming checksum and fixed-header state. -/
theorem with_receiver_spec {R : Type} (inst : ndp.ReceiverView R)
    (e : ndp.Envelope) (receiver : Option R) :
    ∃ result, ndp.Message.with_receiver inst e receiver = ok result ∧ InitialResult e receiver result := by
  by_cases hop : e.hop_limit = 255#u8
  · obtain ⟨sum, checksum, valid⟩ := LinkNdChecksum.checksum_spec e
    refine ⟨.Ok {
      envelope := e, receiver, sum, total := 0#usize,
      header := .RouterSolicitation, fixed := .Start, header_done := false,
      option := .Mtu 0#u32, option_have := 0#usize, option_size := 0#usize,
      option_start := 0#usize, option_fields := .Ignore,
      out := none, done := false, ended := false, sending := false }, ?_, ?_⟩
    · simp [ndp.Message.with_receiver, hop, ndp.HOP_LIMIT, checksum]
    · exact ⟨hop, rfl, rfl, valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨.Err .HopLimit,
      by simp [ndp.Message.with_receiver, hop, ndp.HOP_LIMIT], rfl, hop⟩

theorem receiving_spec {R : Type} (inst : ndp.ReceiverView R)
    (e : ndp.Envelope) (receiver : R) :
    ∃ result, ndp.Message.receiving inst e receiver = ok result ∧ InitialResult e (some receiver) result := by
  obtain ⟨result, call, valid⟩ := with_receiver_spec inst e (some receiver)
  exact ⟨result, by simpa only [ndp.Message.receiving] using call, valid⟩

theorem raw_spec (e : ndp.Envelope) :
    ∃ result, ndp.MessageRawReceiver.raw e = ok result ∧
      InitialResult e (none : Option ndp.RawReceiver) result := by
  obtain ⟨result, call, valid⟩ := with_receiver_spec
    ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView e none
  exact ⟨result, by simpa only [ndp.MessageRawReceiver.raw] using call, valid⟩

#print axioms with_receiver_spec
#print axioms receiving_spec
#print axioms raw_spec

end LinkNdInitial

module
public import DhcpProtoSpec
@[expose] public section

/-! # Checking a decoded datagram by evaluation

A `Message` holds a function (`opts`), so instance search cannot decide
`decode b = .ok rd` or `Conforms b m`. `Message.agrees` compares two messages
field by field and `opts` at each of the 256 option codes. With it,
`decodeCheck` and `conformsCheck` are `Bool` functions of concrete octets,
and `decode_eq_of_check` and `conforms_of_check` turn a `true` result into
the proposition, so a concrete case is proved by kernel evaluation
(`decide +kernel`). -/

namespace Dhcp

/-- Whether two messages agree in every field, `opts` at every code. -/
def Message.agrees (m m' : Message) : Bool :=
  decide (m.op = m'.op) && decide (m.htype = m'.htype) && decide (m.hlen = m'.hlen) &&
    decide (m.hops = m'.hops) && decide (m.xid = m'.xid) && decide (m.secs = m'.secs) &&
    decide (m.broadcast = m'.broadcast) && decide (m.reservedFlags = m'.reservedFlags) &&
    decide (m.ciaddr = m'.ciaddr) && decide (m.yiaddr = m'.yiaddr) &&
    decide (m.siaddr = m'.siaddr) && decide (m.giaddr = m'.giaddr) &&
    decide (m.chaddr = m'.chaddr) && decide (m.sname = m'.sname) && decide (m.file = m'.file) &&
    (List.range 256).all fun c => decide (m.opts (UInt8.ofNat c) = m'.opts (UInt8.ofNat c))

theorem Message.eq_of_agrees {m m' : Message} (h : m.agrees m' = true) : m = m' := by
  cases m; cases m'
  simp only [Message.agrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  congr
  funext c
  simpa using h16 c.toNat c.toNat_lt

/-- Whether `b` decodes to `rd`. -/
def decodeCheck (b : Bytes) (rd : Reading) : Bool :=
  match decode b with
  | .ok r => r.msg.agrees rd.msg && decide (r.instances = rd.instances) &&
      decide (r.deviations = rd.deviations)
  | .error _ => false

theorem decode_eq_of_check {b : Bytes} {rd : Reading} (h : decodeCheck b rd = true) :
    decode b = .ok rd := by
  unfold decodeCheck at h
  split at h
  · next r hr =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hm, hi⟩, hd⟩ := h
    rw [hr]
    cases r; cases rd
    simp only at hm hi hd
    rw [Message.eq_of_agrees hm, hi, hd]
  · cases h

/-- Whether `b` obeys every format rule and means `m`. -/
def conformsCheck (b : Bytes) (m : Message) : Bool :=
  match decode b with
  | .ok rd => rd.msg.agrees m && rd.deviations.isEmpty
  | .error _ => false

theorem conforms_of_check {b : Bytes} {m : Message} (h : conformsCheck b m = true) :
    Conforms b m := by
  unfold conformsCheck at h
  split at h
  · next rd hd =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨rd, hd, Message.eq_of_agrees h.1, h.2⟩
  · cases h

end Dhcp

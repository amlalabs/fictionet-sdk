import SshByteStream
import ByteStream.Slicing

/-!
The server reads at most 255 identification bytes, including CR LF, before
handing the line to the protocol parser. Input is accumulated in reverse
order and reversed once. A completed line stops consumption immediately;
binary-packet bytes sharing its last owned range remain with that owner.
-/

namespace SshSpec.ByteStream.Identification

open _root_.ByteStream.Service

inductive Framer where
  | collecting (count : UInt16) (reversed : Bytes)
  | ready (wire : Bytes)
  deriving DecidableEq, Repr

def initial : Framer := .collecting 0 []

def pending : Framer → Bytes
  | .collecting _ reversed => reversed.reverse
  | .ready wire => wire

def room : Framer → Bool
  | .collecting _ _ => true
  | .ready _ => false

def push : Framer → UInt8 → Option Framer
  | .ready _, _ => none
  | .collecting count reversed, byte =>
      if count.toNat < 255 then
        if byte = 10 ∨ count.toNat = 254 then some (.ready (byte :: reversed).reverse)
        else some (.collecting (count + 1) (byte :: reversed))
      else none

def Valid : Framer → Prop
  | .collecting count reversed =>
      count.toNat = reversed.length ∧ reversed.length < 255 ∧ 10 ∉ reversed
  | .ready wire => wire.length ≤ 255 ∧
      ((∃ line, wire = line ++ [10] ∧ 10 ∉ line) ∨ (wire.length = 255 ∧ 10 ∉ wire))

theorem initial_valid : Valid initial := by simp [Valid, initial]

theorem count_advance {count : UInt16} (bounded : count.toNat < 255) :
    (count + 1).toNat = count.toNat + 1 := by
  rw [UInt16.toNat_add]
  simp only [UInt16.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem push_valid {s next : Framer} {byte : UInt8} (valid : Valid s)
    (pushed : push s byte = some next) : Valid next := by
  cases s with
  | ready => simp [push] at pushed
  | collecting count reversed =>
    rcases valid with ⟨size, bounded, noLF⟩
    have countBound : count.toNat < 255 := by omega
    simp only [push, ite_eq_left countBound] at pushed
    split at pushed
    · rename_i done
      cases pushed
      refine ⟨by simp only [List.length_reverse, List.length_cons]; omega, ?_⟩
      rcases done with rfl | full
      · exact Or.inl ⟨reversed.reverse, List.reverse_cons, by simpa using noLF⟩
      · by_cases delimiter : byte = 10
        · subst byte
          exact Or.inl ⟨reversed.reverse, List.reverse_cons, by simpa using noLF⟩
        · exact Or.inr ⟨by simp only [List.length_reverse, List.length_cons]; omega,
            by simp [noLF, Ne.symm delimiter]⟩
    · rename_i continuing
      cases pushed
      refine ⟨?_, ?_, ?_⟩
      · simp only [count_advance countBound, List.length_cons, size]
      · simp only [List.length_cons]; omega
      · simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm (fun same => continuing (Or.inl same)), noLF⟩

theorem push_pending {s next : Framer} {byte : UInt8}
    (pushed : push s byte = some next) : pending next = pending s ++ [byte] := by
  cases s with
  | ready => simp [push] at pushed
  | collecting =>
    simp only [push] at pushed
    split at pushed
    · split at pushed <;> cases pushed <;> simp [pending, List.reverse_cons]
    · contradiction

theorem push_available {s : Framer} (valid : Valid s) (available : room s = true)
    (byte : UInt8) : ∃ next, push s byte = some next := by
  cases s with
  | ready => simp [room] at available
  | collecting count reversed =>
    have size : count.toNat < 255 := by have := valid.1; have := valid.2.1; omega
    simp only [push, ite_eq_left size]
    split <;> exact ⟨_, rfl⟩

theorem memory {s : Framer} (valid : Valid s) : (pending s).length ≤ 255 := by
  cases s with
  | ready => exact valid.1
  | collecting => simpa [pending] using Nat.le_of_lt valid.2.1

theorem splitLine_noLF {wire : Bytes} (noLF : 10 ∉ wire) : Ssh.splitLine wire = none := by
  induction wire with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.mem_cons, not_or] at noLF
    simp [Ssh.splitLine, Ne.symm noLF.1, ih noLF.2]

theorem splitLine_terminated {line : Bytes} (noLF : 10 ∉ line) (rest : Bytes) :
    Ssh.splitLine (line ++ 10 :: rest) = some (line, rest) := by
  induction line with
  | nil => simp [Ssh.splitLine]
  | cons byte tail ih =>
    simp only [List.mem_cons, not_or] at noLF
    simp [Ssh.splitLine, Ne.symm noLF.1, ih noLF.2]

theorem stripCR_not_incomplete (mode : Ssh.IdentMode) (line : Bytes) :
    Ssh.stripCR mode line ≠ .error .incomplete := by
  unfold Ssh.stripCR
  split <;> first | (simp; done) | (split_ifs <;> simp)

theorem parseIdentBody_not_incomplete (accepted : List Bytes) (line : Bytes) :
    Ssh.parseIdentBody accepted line ≠ .error .incomplete := by
  unfold Ssh.parseIdentBody
  repeat' first | dsimp only | split
  all_goals simp

/-- Reaching the line boundary always gives a final parser result. The
255-byte no-LF boundary is the protocol's tooLong refusal point. -/
theorem ready_not_incomplete {wire : Bytes} (valid : Valid (.ready wire))
    (mode : Ssh.IdentMode) : Ssh.recvClientIdent mode wire ≠ .error .incomplete := by
  have lineResult : Ssh.takeIdentLine mode wire ≠ .error .incomplete := by
    rcases valid.2 with ⟨line, rfl, noLF⟩ | ⟨size, noLF⟩
    · simp only [Ssh.takeIdentLine, splitLine_terminated noLF []]
      split
      · simp
      · cases parsed : Ssh.stripCR mode line with
        | ok body => simp
        | error reason =>
          have := stripCR_not_incomplete mode line
          simpa [parsed] using this
    · simp [Ssh.takeIdentLine, splitLine_noLF noLF, size]
  unfold Ssh.recvClientIdent
  cases parsed : Ssh.takeIdentLine mode wire with
  | error reason => simpa [parsed] using lineResult
  | ok result =>
    rcases result with ⟨body, rest⟩
    simp only
    split
    · simp
    · cases ident : Ssh.parseIdentBody Ssh.serverAccepts body with
      | ok value => simp
      | error reason =>
        have := parseIdentBody_not_incomplete Ssh.serverAccepts body
        simpa [ident] using this

def validIdent (value : Identification) : Bool :=
  value.proto == Ssh.nm "2.0" && value.software.all Ssh.versionChar &&
    (match value.comments with | none => true | some bytes => !bytes.contains 0 && !bytes.contains 10) &&
    decide ((Ssh.identLine value).length ≤ 255)

theorem validIdent_iff (value : Identification) : validIdent value = true ↔ value.SendValid := by
  cases comments : value.comments <;> simp [validIdent, Ssh.Ident.SendValid, comments, and_assoc]

def decode (mode : Ssh.IdentMode) (wire : Bytes) : Option (Input × Bytes) :=
  match Ssh.recvClientIdent mode wire with
  | .ok (value, rest) =>
      some (if validIdent value then .peerIdentification value else .invalidIdentification, rest)
  | .error .incomplete => none
  | .error _ => some (.invalidIdentification, [])

theorem decode_agrees (mode : Ssh.IdentMode) (wire : Bytes) :
    Interface.IdentInput mode wire (decode mode wire) := by
  unfold decode
  cases parsed : Ssh.recvClientIdent mode wire with
  | ok result =>
    rcases result with ⟨value, rest⟩
    simp only [Interface.IdentInput, parsed]
    by_cases accepted : validIdent value = true
    · simp [accepted, (validIdent_iff value).mp accepted]
    · have rejected : ¬ value.SendValid := fun valid => accepted ((validIdent_iff value).mpr valid)
      simp [accepted, rejected]
  | error reason =>
    cases reason <;> simp [Interface.IdentInput, parsed]

theorem ready_decodes {wire : Bytes} (valid : Valid (.ready wire)) (mode : Ssh.IdentMode) :
    ∃ input rest, decode mode wire = some (input, rest) := by
  have complete := ready_not_incomplete valid mode
  unfold decode
  cases parsed : Ssh.recvClientIdent mode wire with
  | ok result => exact ⟨_, _, rfl⟩
  | error reason =>
    cases reason <;> first | exact ⟨_, _, rfl⟩ | simp_all

theorem ready_decode_rest {wire rest : Bytes} {input : Input} {mode : Ssh.IdentMode}
    (valid : Valid (.ready wire)) (decoded : decode mode wire = some (input, rest)) :
    rest = [] := by
  have parserRest : ∀ value tail, Ssh.recvClientIdent mode wire = .ok (value, tail) → tail = [] := by
    intro value tail parsed
    rcases valid.2 with ⟨line, rfl, noLF⟩ | ⟨size, noLF⟩
    · have length : line.length + 1 ≤ 255 := by
        simpa only [List.length_append, List.length_singleton] using valid.1
      cases stripped : Ssh.stripCR mode line with
      | error reason =>
        simp [Ssh.recvClientIdent, Ssh.takeIdentLine, splitLine_terminated noLF [],
          Nat.not_lt.mpr length, stripped] at parsed
      | ok body =>
        simp only [Ssh.recvClientIdent, Ssh.takeIdentLine, splitLine_terminated noLF [],
          ite_eq_right (Nat.not_lt.mpr length), stripped] at parsed
        split at parsed
        · contradiction
        · cases ident : Ssh.parseIdentBody Ssh.serverAccepts body with
          | error reason => simp [ident] at parsed
          | ok result => simp [ident] at parsed; exact parsed.2
    · simp [Ssh.recvClientIdent, Ssh.takeIdentLine, splitLine_noLF noLF, size] at parsed
  unfold decode at decoded
  cases parsed : Ssh.recvClientIdent mode wire with
  | ok result =>
    rcases result with ⟨value, tail⟩
    simp only [parsed, Option.some.injEq, Prod.mk.injEq] at decoded
    exact decoded.2 ▸ parserRest value tail parsed
  | error reason => cases reason <;> simp_all

theorem decode_cases {mode : Ssh.IdentMode} {wire rest : Bytes} {input : Input}
    (decoded : decode mode wire = some (input, rest)) :
    (∃ value, input = .peerIdentification value ∧ value.SendValid) ∨
      input = .invalidIdentification := by
  unfold decode at decoded
  cases parsed : Ssh.recvClientIdent mode wire with
  | ok result =>
    rcases result with ⟨value, tail⟩
    simp only [parsed, Option.some.injEq, Prod.mk.injEq] at decoded
    by_cases accepted : validIdent value = true
    · exact Or.inl ⟨value, (by simpa [accepted] using decoded.1.symm),
        (validIdent_iff value).mp accepted⟩
    · exact Or.inr (by simpa [accepted] using decoded.1.symm)
  | error reason =>
    cases reason <;> simp_all

/-- Every decoded identification reaches an actual engine transition.
The service law connects the concrete sender check to Config's codec. -/
theorem decoded_taken {c : SshSpec.Config} (config : c.Valid)
    (codec : ∀ value, c.codec.identificationValid value = true ↔ value.SendValid)
    {s : SshSpec.State} (live : s.closed = false) (first : s.peerIdentification = none)
    {mode : Ssh.IdentMode} {wire rest : Bytes} {input : Input}
    (decoded : decode mode wire = some (input, rest)) :
    ∃ next, Transition c s input .none next := by
  rcases decode_cases decoded with ⟨value, rfl, valid⟩ | rfl
  · exact ⟨_, .step _ _ _ config (.peerIdentification s value live first
      ((codec value).mpr valid) valid.1)⟩
  · exact ⟨_, .step _ _ _ config (.invalidIdentification s live)⟩

structure Ingress where
  frame : Framer := initial
  held : Option Range := none
  deriving DecidableEq, Repr

def Ingress.room (s : Ingress) : Bool := s.held.isNone && Identification.room s.frame

def Ingress.admit (limits : _root_.ByteStream.Ownership.Limits) (s : Ingress)
    (span : Range) : Option Ingress :=
  if s.room ∧ span.footprint.Fits limits then some { s with held := some span } else none

def Ingress.advance (s : Ingress) : Option Ingress := do
  let span ← s.held
  match span.bytes with
  | [] => none
  | byte :: rest =>
    let next ← push s.frame byte
    pure ⟨next, _root_.ByteStream.Transfer.remainder span rest⟩

def Ingress.Valid (limits : _root_.ByteStream.Ownership.Limits) (s : Ingress) : Prop :=
  Identification.Valid s.frame ∧ ∀ span, s.held = some span → span.footprint.Fits limits

def Ingress.pending (s : Ingress) : Bytes :=
  Identification.pending s.frame ++ _root_.ByteStream.Transfer.remainingBytes s.held

def Ingress.backing (s : Ingress) : Nat := (s.held.map (·.backing)).getD 0

theorem ingress_initial (limits : _root_.ByteStream.Ownership.Limits) :
    Ingress.Valid limits {} := ⟨initial_valid, by simp⟩

theorem ingress_room_takes {limits : _root_.ByteStream.Ownership.Limits}
    {s : Ingress} {span : Range} (available : s.room = true)
    (fits : span.footprint.Fits limits) :
    s.admit limits span = some { s with held := some span } := by
  simp [Ingress.admit, available, fits]

theorem ingress_admit_valid {limits : _root_.ByteStream.Ownership.Limits}
    {s next : Ingress} {span : Range} (valid : s.Valid limits)
    (taken : s.admit limits span = some next) : next.Valid limits := by
  unfold Ingress.admit at taken
  split at taken
  · rename_i accepted
    cases taken
    exact ⟨valid.1, by intro r same; cases same; exact accepted.2⟩
  · contradiction

theorem ingress_advance_valid {limits : _root_.ByteStream.Ownership.Limits}
    {s next : Ingress} (valid : s.Valid limits) (taken : s.advance = some next) :
    next.Valid limits := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons byte rest =>
      cases pushed : push s.frame byte with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        exact ⟨push_valid valid.1 pushed,
          _root_.ByteStream.Transfer.remainder_fits (valid.2 span held)
            (by simp [bytes])⟩

theorem ingress_advance_conserves {s next : Ingress} (taken : s.advance = some next) :
    next.pending = s.pending := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons byte rest =>
      cases pushed : push s.frame byte with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        change Identification.pending frame ++
          _root_.ByteStream.Transfer.remainingBytes (_root_.ByteStream.Transfer.remainder span rest) =
          Identification.pending s.frame ++ _root_.ByteStream.Transfer.remainingBytes s.held
        rw [_root_.ByteStream.Transfer.remainder_bytes, push_pending pushed]
        simp [_root_.ByteStream.Transfer.remainingBytes, held, bytes, List.append_assoc]

theorem ingress_memory {limits : _root_.ByteStream.Ownership.Limits}
    {s : Ingress} (valid : s.Valid limits) :
    s.backing + (Identification.pending s.frame).length ≤ limits.backing + 255 := by
  have bound := memory valid.1
  cases held : s.held with
  | none => simp [Ingress.backing, held]; omega
  | some span =>
    have allocation := (valid.2 span held).2.2
    simp only [Ingress.backing, held, Option.map_some, Option.getD_some]
    exact Nat.add_le_add allocation bound

/-- Once the identification boundary is reached, the unconsumed packet
suffix cannot be scanned as another line. -/
theorem ready_stops (s : Ingress) (wire : Bytes) (ready : s.frame = .ready wire) :
    s.advance = none := by
  cases held : s.held with
  | none => simp [Ingress.advance, held]
  | some span => cases bytes : span.bytes <;> simp [Ingress.advance, held, bytes, ready, push]

/-- Ownership of the unread suffix leaves identification only together
with the engine's actual acceptance or invalid-identification transition.
The next adapter stage receives the same owner, including its backing. -/
inductive Handoff (c : SshSpec.Config) (mode : Ssh.IdentMode) :
    SshSpec.State → Ingress → SshSpec.State → Option Range → Prop where
  | ready {s next : SshSpec.State} {ingress : Ingress} {wire : Bytes} {input : Input} :
      ingress.frame = .ready wire → decode mode wire = some (input, []) →
      Transition c s input .none next → Handoff c mode s ingress next ingress.held

theorem handoff_available {c : SshSpec.Config} (config : c.Valid)
    (codec : ∀ value, c.codec.identificationValid value = true ↔ value.SendValid)
    {s : SshSpec.State} (live : s.closed = false) (first : s.peerIdentification = none)
    {limits : _root_.ByteStream.Ownership.Limits} {ingress : Ingress}
    (valid : ingress.Valid limits) {wire : Bytes} (ready : ingress.frame = .ready wire)
    (mode : Ssh.IdentMode) :
    ∃ next, Handoff c mode s ingress next ingress.held := by
  have framed : Valid (.ready wire) := ready ▸ valid.1
  obtain ⟨input, rest, decoded⟩ := ready_decodes framed mode
  obtain rfl := ready_decode_rest framed decoded
  obtain ⟨next, step⟩ := decoded_taken config codec live first decoded
  exact ⟨next, .ready ready decoded step⟩

theorem handoff_preserves {c : SshSpec.Config} {mode : Ssh.IdentMode}
    {s next : SshSpec.State} {ingress : Ingress} {owner : Option Range}
    (handed : Handoff c mode s ingress next owner) :
    owner = ingress.held ∧ ∃ input wire,
      ingress.frame = .ready wire ∧ decode mode wire = some (input, []) ∧
      Transition c s input .none next := by
  cases handed with
  | ready framed decoded step => exact ⟨rfl, _, _, framed, decoded, step⟩

/-- List-node work for cons and the one final reversal. Packet parsing,
allocation and cryptography are separate costs. -/
def pushWork : Framer → UInt8 → Nat
  | .ready _, _ => 0
  | .collecting count reversed, byte =>
      if count.toNat < 255 then
        if byte = 10 ∨ count.toNat = 254 then reversed.length + 2 else 1
      else 0

def potential : Framer → Nat
  | .ready _ => 0
  | .collecting _ reversed => reversed.length

theorem push_work {s next : Framer} {byte : UInt8} (pushed : push s byte = some next) :
    pushWork s byte + potential next = potential s + 2 := by
  cases s with
  | ready => simp [push] at pushed
  | collecting =>
    simp only [push] at pushed
    split at pushed
    · rename_i capacity
      split at pushed
      · rename_i finished
        cases pushed
        simp [pushWork, capacity, finished, potential]
      · rename_i continuing
        cases pushed
        simp [pushWork, capacity, continuing, potential]
        omega
    · contradiction

inductive Feed : Framer → Bytes → Framer → Nat → Prop where
  | done (s : Framer) : Feed s [] s 0
  | more {s next final : Framer} {byte : UInt8} {rest : Bytes} {work : Nat} :
      push s byte = some next → Feed next rest final work →
      Feed s (byte :: rest) final (pushWork s byte + work)

theorem feed_work {s next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed s bytes next work) :
    work + potential next = potential s + 2 * bytes.length := by
  induction fed with
  | done => simp
  | more pushed tail ih =>
    have one := push_work pushed
    simp only [List.length_cons]
    omega

theorem feed_bytes {s next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed s bytes next work) : pending next = pending s ++ bytes := by
  induction fed with
  | done => simp
  | more pushed tail ih =>
    rw [ih, push_pending pushed]
    simp [List.append_assoc]

theorem framing_work {next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed initial bytes next work) : work ≤ 2 * bytes.length := by
  have total := feed_work fed
  simp only [initial, potential, List.length_nil] at total
  omega

#print axioms count_advance
#print axioms push_valid
#print axioms push_pending
#print axioms push_available
#print axioms memory
#print axioms ready_not_incomplete
#print axioms decode_agrees
#print axioms ready_decodes
#print axioms decoded_taken
#print axioms ingress_admit_valid
#print axioms ingress_advance_valid
#print axioms ingress_advance_conserves
#print axioms ingress_memory
#print axioms ready_stops
#print axioms handoff_available
#print axioms handoff_preserves
#print axioms push_work
#print axioms feed_work
#print axioms feed_bytes
#print axioms framing_work

end SshSpec.ByteStream.Identification

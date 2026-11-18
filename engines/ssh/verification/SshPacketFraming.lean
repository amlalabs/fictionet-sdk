import SshByteStream
import ByteStream.Slicing

/-!
Packet collection for RFC 4253 section 6. The first cipher block determines
the allocation, including the unencrypted MAC. Ready packets are ciphertext,
not authenticated engine input. The cipher argument denotes a snapshot at
this packet boundary; connection to the direction's cipher stream is a
separate adapter obligation. No next header is read until this packet leaves.
-/

namespace SshSpec.ByteStream.PacketFraming

open _root_.ByteStream.Service

structure Config where
  block : UInt64
  mac : UInt64
  limit : UInt64
  deriving DecidableEq, Repr

def Config.header (c : Config) : UInt64 := max 8 c.block

def Config.Valid (c : Config) : Prop := c.header.toNat ≤ c.limit.toNat

theorem header_positive (c : Config) : 0 < c.header.toNat := by
  have h : (8 : UInt64) ≤ c.header := by
    unfold Config.header
    simp only [UInt64.max_def]
    split
    · assumption
    · exact UInt64.le_refl _
  have := UInt64.le_iff_toNat_le.mp h
  change 8 ≤ c.header.toNat at this
  omega

theorem header_exact (c : Config) : c.header.toNat = max c.block.toNat 8 := by
  unfold Config.header
  rw [UInt64.max_def]
  split
  · rename_i large
    have h : 8 ≤ c.block.toNat := UInt64.le_iff_toNat_le.mp large
    simp [Nat.max_eq_left h]
  · rename_i small
    have h : c.block.toNat ≤ 8 := by
      have : ¬ 8 ≤ c.block.toNat := fun h => small (UInt64.le_iff_toNat_le.mpr h)
      omega
    simp [Nat.max_eq_right h]

/-- Length arithmetic is checked before conversion to the machine counter.
The first block is decrypted at the current packet's cipher position. -/
def packetSize (c : Config) (cipher : Ssh.Cipher) (first : Bytes) : Option UInt64 := do
  let (n, _) ← (Ssh.pU32 (cipher.decrypt first)).toOption
  let plain := n.toNat + 4
  let total := plain + c.mac.toNat
  if c.header.toNat ≤ plain ∧ plain % c.header.toNat = 0 ∧ total ≤ c.limit.toNat then
    some (UInt64.ofNat total)
  else none

theorem packetSize_exact {c : Config} {cipher : Ssh.Cipher} {first : Bytes}
    {total : UInt64} (accepted : packetSize c cipher first = some total) :
    ∃ n rest, Ssh.pU32 (cipher.decrypt first) = .ok (n, rest) ∧
      c.header.toNat ≤ n.toNat + 4 ∧ (n.toNat + 4) % c.header.toNat = 0 ∧
      total.toNat = n.toNat + 4 + c.mac.toNat ∧ total.toNat ≤ c.limit.toNat := by
  unfold packetSize at accepted
  cases parsed : Ssh.pU32 (cipher.decrypt first) with
  | error error => simp [parsed, Except.toOption, Bind.bind, Option.bind] at accepted
  | ok pair =>
    rcases pair with ⟨n, rest⟩
    simp only [parsed, Except.toOption, Bind.bind, Option.bind] at accepted
    split at accepted
    · rename_i bounds
      cases accepted
      have exactSize : (UInt64.ofNat (n.toNat + 4 + c.mac.toNat)).toNat =
          n.toNat + 4 + c.mac.toNat :=
        UInt64.toNat_ofNat_of_lt' (by have := c.limit.toNat_lt; change n.toNat + 4 + c.mac.toNat < 18446744073709551616; omega)
      exact ⟨n, rest, rfl, bounds.1, bounds.2.1, exactSize, by simpa only [exactSize] using bounds.2.2⟩
    · contradiction

inductive Framer where
  | head (remaining : UInt64) (reversed : Bytes)
  | body (total remaining : UInt64) (reversed : Bytes)
  | ready (wire : Bytes)
  | rejected (first : Bytes)
  deriving DecidableEq, Repr

def initial (c : Config) : Framer := .head c.header []

def pending : Framer → Bytes
  | .head _ rev | .body _ _ rev => rev.reverse
  | .ready wire | .rejected wire => wire

def room : Framer → Bool
  | .head _ _ | .body _ _ _ => true
  | _ => false

def start (c : Config) (cipher : Ssh.Cipher) (rev : Bytes) : Framer :=
  let first := rev.reverse
  match packetSize c cipher first with
  | none => .rejected first
  | some total =>
      if total ≤ c.header then .ready first
      else .body total (total - c.header) rev

def push (c : Config) (cipher : Ssh.Cipher) : Framer → UInt8 → Option Framer
  | .head remaining rev, byte =>
      if remaining ≤ 1 then some (start c cipher (byte :: rev))
      else some (.head (remaining - 1) (byte :: rev))
  | .body total remaining rev, byte =>
      if remaining ≤ 1 then some (.ready (byte :: rev).reverse)
      else some (.body total (remaining - 1) (byte :: rev))
  | _, _ => none

def Valid (c : Config) (cipher : Ssh.Cipher) : Framer → Prop
  | .head remaining rev =>
      0 < remaining.toNat ∧ rev.length + remaining.toNat = c.header.toNat
  | .body total remaining rev =>
      0 < remaining.toNat ∧ rev.length + remaining.toNat = total.toNat ∧
      c.header.toNat ≤ rev.length ∧ total.toNat ≤ c.limit.toNat ∧
      packetSize c cipher (rev.reverse.take c.header.toNat) = some total
  | .ready wire =>
      ∃ total, wire.length = total.toNat ∧ total.toNat ≤ c.limit.toNat ∧
        packetSize c cipher (wire.take c.header.toNat) = some total
  | .rejected first =>
      first.length = c.header.toNat ∧ packetSize c cipher first = none

theorem initial_valid (c : Config) (cipher : Ssh.Cipher) : Valid c cipher (initial c) :=
  ⟨header_positive c, by simp⟩

theorem start_pending (c : Config) (cipher : Ssh.Cipher) (rev : Bytes) :
    pending (start c cipher rev) = rev.reverse := by
  dsimp only [start]
  split
  · rfl
  · split <;> rfl

theorem start_valid {c : Config} {cipher : Ssh.Cipher} {rev : Bytes}
    (length : rev.length = c.header.toNat) : Valid c cipher (start c cipher rev) := by
  have take : rev.reverse.take c.header.toNat = rev.reverse := by
    apply List.take_of_length_le
    simp [length]
  dsimp only [start]
  split
  · rename_i bad
    exact ⟨by simpa using length, bad⟩
  · rename_i total accepted
    obtain ⟨n, rest, parsed, header, aligned, size, bound⟩ := packetSize_exact accepted
    have minimum : c.header.toNat ≤ total.toNat := by omega
    split
    · rename_i complete
      have := UInt64.le_iff_toNat_le.mp complete
      exact ⟨total, by simp; omega, bound, by simpa only [take] using accepted⟩
    · rename_i more
      have greater : c.header.toNat < total.toNat := by
        have : ¬ total.toNat ≤ c.header.toNat := fun h => more (UInt64.le_iff_toNat_le.mpr h)
        omega
      have sub : (total - c.header).toNat = total.toNat - c.header.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr minimum)
      exact ⟨by rw [sub]; omega, by rw [sub]; omega, length.ge, bound, by simpa only [take] using accepted⟩

theorem push_pending {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {byte : UInt8}
    (taken : push c cipher s byte = some next) : pending next = pending s ++ [byte] := by
  cases s with
  | head =>
    simp only [push] at taken
    split at taken <;> cases taken
    · rw [start_pending]; simp [pending, List.reverse_cons]
    · simp [pending, List.reverse_cons]
  | body =>
    simp only [push] at taken
    split at taken <;> cases taken <;> simp [pending, List.reverse_cons]
  | ready | rejected => simp [push] at taken

theorem counter_last {remaining : UInt64} (positive : 0 < remaining.toNat)
    (last : remaining ≤ 1) : remaining.toNat = 1 := by
  have := UInt64.le_iff_toNat_le.mp last
  change remaining.toNat ≤ 1 at this
  omega

theorem counter_more {remaining : UInt64} (more : ¬ remaining ≤ 1) :
    1 < remaining.toNat ∧ (remaining - 1).toNat = remaining.toNat - 1 := by
  have gt : 1 < remaining.toNat := by
    have : ¬ remaining.toNat ≤ 1 := fun h => more (UInt64.le_iff_toNat_le.mpr h)
    omega
  exact ⟨gt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ remaining.toNat; omega))⟩

theorem push_valid {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {byte : UInt8}
    (valid : Valid c cipher s) (taken : push c cipher s byte = some next) :
    Valid c cipher next := by
  cases s with
  | head remaining rev =>
    rcases valid with ⟨positive, size⟩
    simp only [push] at taken
    split at taken
    · rename_i last
      cases taken
      have := counter_last positive last
      exact start_valid (by simp; omega)
    · rename_i more
      cases taken
      obtain ⟨gt, sub⟩ := counter_more more
      exact ⟨by rw [sub]; omega, by simp only [List.length_cons, sub]; omega⟩
  | body total remaining rev =>
    rcases valid with ⟨positive, size, header, bound, accepted⟩
    have take : (byte :: rev).reverse.take c.header.toNat =
        rev.reverse.take c.header.toNat := by
      rw [List.reverse_cons, List.take_append_of_le_length (by simpa using header)]
    simp only [push] at taken
    split at taken
    · rename_i last
      cases taken
      have := counter_last positive last
      exact ⟨total, by simp; omega, bound, by simpa only [take] using accepted⟩
    · rename_i more
      cases taken
      obtain ⟨gt, sub⟩ := counter_more more
      exact ⟨by rw [sub]; omega, by simp only [List.length_cons, sub]; omega,
        by simp only [List.length_cons]; omega, bound, by simpa only [take] using accepted⟩
  | ready | rejected => simp [push] at taken

theorem memory {c : Config} {cipher : Ssh.Cipher} {s : Framer}
    (config : c.Valid) (valid : Valid c cipher s) : (pending s).length ≤ c.limit.toNat := by
  cases s with
  | head => have := valid.2; simp only [pending, List.length_reverse]; exact Nat.le_trans (by omega) config
  | body => have := valid.2.1; have := valid.2.2.2.1; simp only [pending, List.length_reverse]; omega
  | ready => obtain ⟨_, size, bound, _⟩ := valid; simpa only [pending, size] using bound
  | rejected => simpa only [pending, valid.1] using (show c.header.toNat ≤ c.limit.toNat from config)

theorem room_accepts (c : Config) (cipher : Ssh.Cipher) (s : Framer) (byte : UInt8)
    (available : room s = true) : ∃ next, push c cipher s byte = some next := by
  cases s with
  | head | body => simp only [push]; split <;> exact ⟨_, rfl⟩
  | ready | rejected => simp [room] at available

/-- The same allocation predicate as the native packet codec, before its
platform-sized conversion. Authentication is deliberately absent here. -/
def LengthFits (c : Config) (n : UInt32) : Prop :=
  5 ≤ n.toNat + 4 ∧ (n.toNat + 4) % c.header.toNat = 0 ∧
    n.toNat + 4 + c.mac.toNat ≤ c.limit.toNat

theorem packetSize_complete {c : Config} {cipher : Ssh.Cipher} {first rest : Bytes}
    {n : UInt32} (parsed : Ssh.pU32 (cipher.decrypt first) = .ok (n, rest))
    (fits : LengthFits c n) :
    packetSize c cipher first = some (UInt64.ofNat (n.toNat + 4 + c.mac.toNat)) := by
  have minimum : c.header.toNat ≤ n.toNat + 4 :=
    Nat.le_of_dvd (by have := fits.1; omega) (Nat.dvd_of_mod_eq_zero fits.2.1)
  simp only [packetSize, parsed, Except.toOption, Bind.bind, Option.bind]
  exact ite_eq_left ⟨minimum, fits.2⟩

def Config.framing (c : Config) (mac : Nat → Bytes → Bytes) : Ssh.Framing :=
  ⟨c.block.toNat, c.mac.toNat, mac⟩

/-- No packet accepted by the protocol is lost at allocation admission,
provided the first-block decryption yields its actual length field. -/
theorem packetSize_protocol_complete {c : Config} {cipher : Ssh.Cipher}
    {first rest payload unenc tag : Bytes} {n : UInt32} {mac : Nat → Bytes → Bytes} {seq : Nat}
    (packet : Ssh.RecvPacketForm (c.framing mac) c.limit.toNat seq payload unenc tag)
    (parsed : Ssh.pU32 (cipher.decrypt first) = .ok (n, rest))
    (length : n.toNat + 4 = unenc.length) :
    packetSize c cipher first = some (UInt64.ofNat (unenc.length + c.mac.toNat)) := by
  obtain ⟨padding, _, aligned, _, wire, _, macLength, capacity⟩ := packet
  have size : unenc.length = 5 + payload.length + padding.length := by
    rw [wire]
    simp [Ssh.unencryptedPacket, Ssh.beNat]
    omega
  have fits : LengthFits c n := by
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [length, size, header_exact, Config.framing, Ssh.Framing.align] using aligned
    · change tag.length = c.mac.toNat at macLength
      omega
  simpa only [length] using packetSize_complete parsed fits

/-- Retained collection state at step boundaries. A reversal can also
temporarily allocate up to one packet. Cipher and parser scratch is separate. -/
structure Ingress where
  frame : Framer
  held : Option Range := none
  deriving DecidableEq, Repr

def Ingress.initial (c : Config) : Ingress := ⟨PacketFraming.initial c, none⟩

def Ingress.room (s : Ingress) : Bool := s.held.isNone && PacketFraming.room s.frame

def Ingress.admit (limits : _root_.ByteStream.Ownership.Limits) (s : Ingress)
    (span : Range) : Option Ingress :=
  if s.room ∧ span.footprint.Fits limits then some { s with held := some span } else none

def Ingress.advance (c : Config) (cipher : Ssh.Cipher) (s : Ingress) : Option Ingress := do
  let span ← s.held
  match span.bytes with
  | [] => none
  | byte :: rest =>
    let next ← push c cipher s.frame byte
    pure ⟨next, _root_.ByteStream.Transfer.remainder span rest⟩

def Ingress.Valid (c : Config) (cipher : Ssh.Cipher)
    (limits : _root_.ByteStream.Ownership.Limits) (s : Ingress) : Prop :=
  PacketFraming.Valid c cipher s.frame ∧
    ∀ span, s.held = some span → span.footprint.Fits limits

def Ingress.pending (s : Ingress) : Bytes :=
  PacketFraming.pending s.frame ++ _root_.ByteStream.Transfer.remainingBytes s.held

def Ingress.backing (s : Ingress) : Nat := (s.held.map (·.backing)).getD 0

theorem ingress_initial (c : Config) (cipher : Ssh.Cipher)
    (limits : _root_.ByteStream.Ownership.Limits) :
    (Ingress.initial c).Valid c cipher limits := ⟨initial_valid c cipher, by simp [Ingress.initial]⟩

theorem ingress_room_takes {limits : _root_.ByteStream.Ownership.Limits}
    {s : Ingress} {span : Range} (available : s.room = true)
    (fits : span.footprint.Fits limits) :
    s.admit limits span = some { s with held := some span } := by
  simp [Ingress.admit, available, fits]

theorem ingress_admit_valid {c : Config} {cipher : Ssh.Cipher}
    {limits : _root_.ByteStream.Ownership.Limits}
    {s next : Ingress} {span : Range} (valid : s.Valid c cipher limits)
    (taken : s.admit limits span = some next) : next.Valid c cipher limits := by
  unfold Ingress.admit at taken
  split at taken
  · rename_i accepted
    cases taken
    exact ⟨valid.1, by intro r same; cases same; exact accepted.2⟩
  · contradiction

theorem ingress_advance_valid {c : Config} {cipher : Ssh.Cipher}
    {limits : _root_.ByteStream.Ownership.Limits}
    {s next : Ingress} (valid : s.Valid c cipher limits)
    (taken : s.advance c cipher = some next) : next.Valid c cipher limits := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons byte rest =>
      cases pushed : push c cipher s.frame byte with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        exact ⟨push_valid valid.1 pushed,
          _root_.ByteStream.Transfer.remainder_fits (valid.2 span held) (by simp [bytes])⟩

theorem ingress_advance_conserves {c : Config} {cipher : Ssh.Cipher} {s next : Ingress}
    (taken : s.advance c cipher = some next) : next.pending = s.pending := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons byte rest =>
      cases pushed : push c cipher s.frame byte with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        change PacketFraming.pending frame ++
          _root_.ByteStream.Transfer.remainingBytes (_root_.ByteStream.Transfer.remainder span rest) =
          PacketFraming.pending s.frame ++ _root_.ByteStream.Transfer.remainingBytes s.held
        rw [_root_.ByteStream.Transfer.remainder_bytes, push_pending pushed]
        simp [_root_.ByteStream.Transfer.remainingBytes, held, bytes, List.append_assoc]

theorem ingress_memory {c : Config} {cipher : Ssh.Cipher} (config : c.Valid)
    {limits : _root_.ByteStream.Ownership.Limits} {s : Ingress} (valid : s.Valid c cipher limits) :
    s.backing + (PacketFraming.pending s.frame).length ≤ limits.backing + c.limit.toNat := by
  have bound := memory config valid.1
  cases held : s.held with
  | none => simp [Ingress.backing, held]; omega
  | some span =>
    have allocation := (valid.2 span held).2.2
    simp only [Ingress.backing, held, Option.map_some, Option.getD_some]
    exact Nat.add_le_add allocation bound

/-- A shared range can contain the next epoch's first packet. Its suffix
stays untouched until authentication and the current packet's engine step. -/
theorem stopped_keeps_suffix (c : Config) (cipher : Ssh.Cipher) (s : Ingress)
    (stopped : PacketFraming.room s.frame = false) : s.advance c cipher = none := by
  cases held : s.held with
  | none => simp [Ingress.advance, held]
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes]
    | cons byte rest =>
      cases frame : s.frame <;> simp_all [room, Ingress.advance, push]

theorem advance_decreases {c : Config} {cipher : Ssh.Cipher} {s next : Ingress}
    (taken : s.advance c cipher = some next) :
    (_root_.ByteStream.Transfer.remainingBytes next.held).length + 1 =
      (_root_.ByteStream.Transfer.remainingBytes s.held).length := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons byte rest =>
      cases pushed : push c cipher s.frame byte with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        simp [_root_.ByteStream.Transfer.remainingBytes, _root_.ByteStream.Transfer.remainder,
          bytes]
        cases rest <;> simp

inductive Advances (c : Config) (cipher : Ssh.Cipher) : Ingress → Ingress → Nat → Prop
  | done (s) : Advances c cipher s s 0
  | more {s next final count} : s.advance c cipher = some next →
      Advances c cipher next final count → Advances c cipher s final (count + 1)

/-- Each internal advance consumes a byte. Collection reaches either the
end of this owner or a packet boundary in at most the owner's visible size. -/
theorem finite_drain (c : Config) (cipher : Ssh.Cipher) (s : Ingress) :
    ∃ next count, Advances c cipher s next count ∧ next.advance c cipher = none ∧
      count ≤ (_root_.ByteStream.Transfer.remainingBytes s.held).length := by
  generalize size : (_root_.ByteStream.Transfer.remainingBytes s.held).length = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases taken : s.advance c cipher with
    | none => exact ⟨s, 0, .done s, taken, Nat.zero_le _⟩
    | some middle =>
      have smaller := advance_decreases taken
      obtain ⟨next, count, steps, stopped, bound⟩ :=
        ih (_root_.ByteStream.Transfer.remainingBytes middle.held).length (by omega) middle rfl
      exact ⟨next, count + 1, .more taken steps, stopped, by omega⟩

/-- With a nonempty held range, collection can stop only at ready or
rejected. Exhausted engine receive room does not cause an internal spin. -/
theorem drain_reason {c : Config} {cipher : Ssh.Cipher}
    {limits : _root_.ByteStream.Ownership.Limits} {s : Ingress}
    (valid : s.Valid c cipher limits) (stopped : s.advance c cipher = none) :
    s.held = none ∨ PacketFraming.room s.frame = false := by
  cases held : s.held with
  | none => exact Or.inl rfl
  | some span =>
    right
    cases available : PacketFraming.room s.frame
    · rfl
    · have nonempty := (valid.2 span held).1
      cases bytes : span.bytes with
      | nil =>
        change 0 < span.bytes.length at nonempty
        simp [bytes] at nonempty
      | cons byte rest =>
        obtain ⟨next, pushed⟩ := room_accepts c cipher s.frame byte available
        simp [Ingress.advance, held, bytes, pushed] at stopped

/-- Collection work only: cons, the first-block reversal, and the final
packet reversal. Header parsing, cipher work and authentication are excluded. -/
def pushWork : Framer → Nat
  | .head remaining rev | .body _ remaining rev =>
      if remaining ≤ 1 then rev.length + 2 else 1
  | _ => 0

def potential : Framer → Nat
  | .head _ rev => 2 * rev.length
  | .body _ _ rev => rev.length
  | _ => 0

theorem start_potential (c : Config) (cipher : Ssh.Cipher) (rev : Bytes) :
    potential (start c cipher rev) ≤ rev.length := by
  dsimp only [start]
  split
  · simp [potential]
  · split <;> simp [potential]

theorem push_work {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {byte : UInt8}
    (taken : push c cipher s byte = some next) :
    pushWork s + potential next ≤ 3 + potential s := by
  cases s with
  | head remaining rev =>
    simp only [push] at taken
    split at taken
    · rename_i last
      cases taken
      have bound := start_potential c cipher (byte :: rev)
      simp only [pushWork, ite_eq_left last, potential, List.length_cons] at *
      omega
    · rename_i more
      cases taken
      simp only [pushWork, ite_eq_right more, potential, List.length_cons]
      omega
  | body total remaining rev =>
    simp only [push] at taken
    split at taken
    · rename_i last
      cases taken
      simp only [pushWork, ite_eq_left last, potential]
      omega
    · rename_i more
      cases taken
      simp only [pushWork, ite_eq_right more, potential, List.length_cons]
      omega
  | ready | rejected => simp [push] at taken

inductive Feed (c : Config) (cipher : Ssh.Cipher) : Framer → Bytes → Framer → Nat → Prop
  | done (s : Framer) : Feed c cipher s [] s 0
  | more {s next final : Framer} {byte : UInt8} {rest : Bytes} {work : Nat} :
      push c cipher s byte = some next → Feed c cipher next rest final work →
      Feed c cipher s (byte :: rest) final (pushWork s + work)

theorem feed_work {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed c cipher s bytes next work) :
    work + potential next ≤ potential s + 3 * bytes.length := by
  induction fed with
  | done => simp
  | more taken _ ih => have := push_work taken; simp only [List.length_cons]; omega

theorem feed_bytes {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed c cipher s bytes next work) : pending next = pending s ++ bytes := by
  induction fed with
  | done => simp
  | more taken _ ih => rw [ih, push_pending taken]; simp [List.append_assoc]

theorem feed_valid {c : Config} {cipher : Ssh.Cipher} {s next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed c cipher s bytes next work) (valid : Valid c cipher s) : Valid c cipher next := by
  induction fed with
  | done => exact valid
  | more taken _ ih => exact ih (push_valid valid taken)

theorem framing_work {c : Config} {cipher : Ssh.Cipher} {next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed c cipher (initial c) bytes next work) : work ≤ 3 * bytes.length := by
  have := feed_work fed
  simp only [initial, potential, List.length_nil, Nat.mul_zero, Nat.zero_add] at this
  omega

theorem feed_size {c : Config} {cipher : Ssh.Cipher} (config : c.Valid)
    {next : Framer} {bytes : Bytes} {work : Nat}
    (fed : Feed c cipher (initial c) bytes next work) : bytes.length ≤ c.limit.toNat := by
  have bound := memory config (feed_valid fed (initial_valid c cipher))
  have same := feed_bytes fed
  rw [same] at bound
  simpa only [initial, pending, List.reverse_nil, List.nil_append] using bound

private def collect (c : Config) (cipher : Ssh.Cipher) (bytes : Bytes) : Option Framer :=
  bytes.foldlM (push c cipher) (initial c)

private def exampleConfig : Config := ⟨8, 4, 35000⟩

private def examplePacket : Bytes := [0, 0, 0, 12, 4, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0]

/-- An aligned packet over the allocation ceiling stops at its first block. -/
example : collect exampleConfig Ssh.Cipher.none [0, 0, 255, 252, 4, 0, 0, 0] =
    some (.rejected [0, 0, 255, 252, 4, 0, 0, 0]) := by decide

/-- The unencrypted MAC must also arrive before a packet becomes ready. -/
example : collect exampleConfig Ssh.Cipher.none examplePacket =
    some (.body 20 4 examplePacket.reverse) := by decide

example : collect exampleConfig Ssh.Cipher.none (examplePacket ++ [1, 2, 3, 4]) =
    some (.ready (examplePacket ++ [1, 2, 3, 4])) := by decide

/-- A malicious MAC size cannot wrap the sum into a small allocation. -/
example : packetSize ⟨8, 18446744073709551615, 18446744073709551615⟩
    Ssh.Cipher.none [0, 0, 0, 12, 4, 1, 2, 3] = none := by decide

/-- Packet length is read from decryption, not directly from ciphertext. -/
example : packetSize exampleConfig ⟨id, fun bs => bs.map (fun b => b ^^^ 255)⟩
    [255, 255, 255, 243, 251, 254, 253, 252] = some 20 := by decide

#print axioms packetSize_exact
#print axioms push_valid
#print axioms memory
#print axioms packetSize_complete
#print axioms packetSize_protocol_complete
#print axioms ingress_advance_valid
#print axioms ingress_advance_conserves
#print axioms ingress_memory
#print axioms stopped_keeps_suffix
#print axioms finite_drain
#print axioms drain_reason
#print axioms framing_work
#print axioms feed_size

end SshSpec.ByteStream.PacketFraming

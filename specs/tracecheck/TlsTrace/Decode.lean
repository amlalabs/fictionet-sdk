import TlsTrace.Decide

namespace TlsTrace
open Tls

abbrev Reader (α : Type) := StateT Bytes Option α

def takeBytes (n : Nat) : Reader Bytes := fun rest =>
  let bs := rest.take n
  if bs.length = n then some (bs, rest.drop n) else none

def uint (n : Nat) : Reader Nat :=
  (·.foldl (fun value b => value * 256 + b.toNat) 0) <$> takeBytes n

def vector (n : Nat) : Reader Bytes := do
  takeBytes (← uint n)

def many (item : Reader α) : Nat → Reader (List α)
  | 0 => fun rest => if rest.isEmpty then some ([], []) else none
  | n + 1 => fun rest => if rest.isEmpty then some ([], []) else
    (do return (← item) :: (← many item n)).run rest

def exactRead (item : Reader α) (bs : Bytes) : Option α := do
  let (a, rest) ← item.run bs
  if rest.isEmpty then some a else none

def vectorItems (n : Nat) (item : Reader α) : Reader (List α) := do
  let bs ← vector n
  exactRead (many item bs.length) bs

def ext : Reader Extension := do
  pure ⟨UInt16.ofNat (← uint 2), ← vector 2⟩

def exts : Reader (List Extension) := vectorItems 2 ext

def clientHello : Reader Body := do
  let version ← uint 2
  let random ← takeBytes 32
  let session ← vector 1
  let suites ← vectorItems 2 (UInt16.ofNat <$> uint 2)
  let compression ← vector 1
  let extensions ← exts
  pure (.clientHello ⟨UInt16.ofNat version, random, session, suites, compression, some extensions⟩)

def serverHello : Reader Body := do
  let version ← uint 2
  let random ← takeBytes 32
  let session ← vector 1
  let suite ← uint 2
  let compression ← uint 1
  let extensions ← exts
  pure (.serverHello ⟨UInt16.ofNat version, random, session, UInt16.ofNat suite,
    UInt8.ofNat compression, some extensions⟩)

def certificateEntry : Reader CertificateEntry := do
  pure ⟨← vector 3, ← exts⟩

def bodyReader : UInt8 → Option (Reader Body)
  | 1 => some clientHello
  | 2 => some serverHello
  | 4 => some (do pure (.newSessionTicket
      ⟨UInt32.ofNat (← uint 4), UInt32.ofNat (← uint 4), ← vector 1, ← vector 2, ← exts⟩))
  | 8 => some (Body.encryptedExtensions <$> exts)
  | 11 => some (do pure (.certificate ⟨← vector 1, ← vectorItems 3 certificateEntry⟩))
  | 13 => some (do pure (.certificateRequest ⟨← vector 1, ← exts⟩))
  | 15 => some (do pure (.certificateVerify ⟨UInt16.ofNat (← uint 2), ← vector 2⟩))
  | 20 => some (fun bs => some (.finished bs, []))
  | 24 => some (do pure (.keyUpdate (UInt8.ofNat (← uint 1))))
  | _ => none

def decodeBody (m : Handshake) : Option Body := do
  let body ← exactRead (← bodyReader m.msgType) m.body
  if body.msgType == m.msgType && body.enc == m.body then some body else none

def handshakes (bs : Bytes) : Option (List Handshake) :=
  exactRead (many (do pure ⟨UInt8.ofNat (← uint 1), ← vector 3⟩) (bs.length / 4)) bs

end TlsTrace

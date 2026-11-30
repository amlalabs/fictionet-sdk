import Link.Facts.Core

namespace LinkEthFacts

def client (b : Link.Bytes) (h lt : Nat) : Except Link.Eth.Error Link.Eth.Payload :=
  let data := b.drop h
  if lt ≤ 1500 then
    if lt > data.length then .error .lengthMismatch
    else if lt < data.length ∧ ¬ Link.Eth.padAllowed h lt b.length then .error .lengthMismatch
    else .ok (.llc (data.take lt))
  else if lt < 1536 then .error .undefinedLengthType
  else .ok (.typed lt data)

theorem untagged (b : Link.Bytes) (hs : 60 ≤ b.length) (hl : b.length ≤ 1996)
    (ht : Link.be16At b 12 ≠ 0x8100) :
    Link.Eth.decode b = (client b 14 (Link.be16At b 12)).map
      (fun p => ⟨Link.Eth.macAt b 0, Link.Eth.macAt b 6, none, p⟩) := by
  unfold Link.Eth.decode Link.Eth.decodeFor Link.Eth.decodeLeast client
  simp only [Link.Eth.minFrameNoFcs, Link.Eth.tpidCTag, ht, ↓reduceIte,
    show ¬b.length < 60 by omega, show ¬b.length > 1996 by omega,
    Link.Eth.FrameLimit.withoutFcs, true_and, Option.map_none,
    reduceCtorEq, Nat.reduceSub, Link.Eth.maxClientData, Link.Eth.minType]
  split_ifs <;> rfl

theorem tagged (b : Link.Bytes) (hs : 60 ≤ b.length) (hl : b.length ≤ 1996)
    (ht : Link.be16At b 12 = 0x8100) :
    Link.Eth.decode b =
      let tag := Link.Eth.tciOf (Link.byteAt b 14) (Link.byteAt b 15)
      if tag.vid.val = Link.Eth.reservedVid then .error .reservedVid
      else (client b 18 (Link.be16At b 16)).map
        (fun p => ⟨Link.Eth.macAt b 0, Link.Eth.macAt b 6, some tag, p⟩) := by
  unfold Link.Eth.decode Link.Eth.decodeFor Link.Eth.decodeLeast client
  simp only [Link.Eth.minFrameNoFcs, Link.Eth.tpidCTag, ht, ↓reduceIte,
    show ¬b.length < 60 by omega, show ¬b.length > 1996 by omega,
    Link.Eth.FrameLimit.withoutFcs, true_and, Option.map_some,
    Option.some.injEq, Nat.reduceSub, Link.Eth.maxClientData, Link.Eth.minType]
  split_ifs <;> rfl

end LinkEthFacts

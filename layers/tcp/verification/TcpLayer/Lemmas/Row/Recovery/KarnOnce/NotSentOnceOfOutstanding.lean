import TcpProtoSpec.Endpoint
import TcpSerialEquivalence
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowRecoveryKarnOnce

/-- **A send that occupies a position outstanding before it is not sent once** (RFC 6298
section 3): the stream send that last made the position outstanding is the other
transmission. -/
theorem not_sentOnce_of_outstanding {M : Type} (a : Agreed) (net : Network) (cfg : LocalConfig)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) (y : UInt32) (hshape : ShapeOk tr)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (hout : outstanding (sndState a (proj tr)) y = true)
    (hocc : occupies x.seg y = true) :
    ¬ sentOnce a (tr ++ [.sent x m]) tr.length x := by
  intro hso
  obtain ⟨j, z, m', hj, hz, hs, ho, hcont⟩ :=
    outstanding_witness a net cfg tr y hshape hev tr.length (Nat.le_refl _)
      (by rw [List.take_length]; exact hout)
  have hz' : (tr ++ [Entry.sent x m])[j]? = some (.sent z m') := by
    rw [List.getElem?_append_left hj]; exact hz
  have hs' : streamSend a (proj ((tr ++ [Entry.sent x m]).take j)) z.seg = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hj)]; exact hs
  have := hso j (by simp; omega) (by omega) z m' hz' hs' y hocc (fun l h1 h2 => by
    have hmin : min tr.length j = j := by omega
    have hmax : max tr.length j = tr.length := by omega
    rw [hmin] at h1; rw [hmax] at h2
    rw [List.take_append_of_le_length h2]
    exact hcont l h1 h2)
  rw [ho] at this
  cases this

#print axioms not_sentOnce_of_outstanding

end TcpLayerTopRowRecoveryKarnOnce

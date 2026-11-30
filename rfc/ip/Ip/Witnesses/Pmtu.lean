import Ip.Witnesses.Fixtures

section

namespace FictionetSpec.Ip.Host
namespace Witness
/-- On such a path the search goes 1500, 1006, 508, 296, 68. -/
example : (List.range 5).map (plateauRun 1500 (fun _ => (1500, 20))) = [1500, 1006, 508, 296, 68] := by
  decide

end Witness
end FictionetSpec.Ip.Host

end

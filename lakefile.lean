import Lake
open Lake DSL
package HilbertTensorPrices where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩]

-- OpenAI Math checks the locations as well as the revisions of these dependencies.
require OAI from git "https://github.com/openai/math.git" @ "3344da59991ed94f9ba711217b29c1d760badfa6" / "lean"
require «iut» from ".lake/packages/OAI/lean/.lake/packages/iut"
require «tate-curves-theta» from ".lake/packages/OAI/lean/.lake/packages/tate-curves-theta"
require «genl» from ".lake/packages/OAI/lean/.lake/packages/genl"
require «heights» from ".lake/packages/OAI/lean/.lake/packages/heights"
require «pi1» from ".lake/packages/OAI/lean/.lake/packages/pi1"
require «orbicurve-cores» from ".lake/packages/OAI/lean/.lake/packages/orbicurve-cores"
require «oka» from ".lake/packages/OAI/lean/.lake/packages/oka"
require «tempered-fundamental-groups» from ".lake/packages/OAI/lean/.lake/packages/tempered-fundamental-groups"
require «elliptic-curves» from ".lake/packages/OAI/lean/.lake/packages/elliptic-curves"
require «formal-schemes» from ".lake/packages/OAI/lean/.lake/packages/formal-schemes"
require «belyi» from ".lake/packages/OAI/lean/.lake/packages/belyi"

@[default_target] lean_lib HilbertTensorPrices

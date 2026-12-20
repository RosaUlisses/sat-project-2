#include <list>
#include <stack>
#include <queue>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <bits/stdc++.h>


using std::list;
using std::stack;
using std::queue;
using std::string;
using std::fstream;
using std::vector;


class callStackTuple
{
    
public:
    int id;
    char status;
};

class variable
{
public:
    int id;
    list<int> posOccurences;
    list<int> negOccurences;
    int value;
};
 
class clause
{
public:
    int id;
    int sat;
    list<int> vars;
    list<int> active;
};

bool contains(list<int> l, int n) {
    for(int i : l) {
        if(i == n) {
            return true;
        }
    }
    return false;
}

std::vector<std::string> split(const std::string& str, const std::regex& pattern) {
    
    std::sregex_token_iterator first{str.begin(), str.end(), pattern, -1};
    std::sregex_token_iterator last;
    return {first, last};
}

void clear( std::queue<clause> &q )
{
   std::queue<clause> empty;
   std::swap( q, empty );
}

clause* getClause(list<clause> &clauses, int id) {
    for (clause &c : clauses) {
        if (c.id == id) return &c;
    }
    return nullptr;
}


bool setOne(list<variable> &variables, list<clause> &clauses, queue<clause> &propagationQueue, int id) {
    for (variable &v : variables) {
        if (v.id == id) {
            v.value = 1;
            for (clause &c : clauses) {
                
                if (contains(v.posOccurences, c.id) && c.sat == 0 && contains(c.active, v.id)) {
                    c.sat = v.id;
                } else if (contains(v.negOccurences, c.id) && c.sat == 0 && contains(c.active, -v.id)) {
                    c.active.remove(-v.id);
                    if (c.sat == 0 && c.active.size() == 1) {
                        propagationQueue.push(c);
                    

                    } else if (c.active.size() == 0 && c.sat == 0) {
                        return true;
                    }
                } 
            }
            break;
        }
    }
    return false;
}

bool setZero (list<variable> &variables, list<clause> &clauses, queue<clause> &propagationQueue, int id) {
     for (variable &v : variables) {
        if (v.id == id) {
            v.value = 0;
            for (clause &c : clauses) {
                 if (contains(v.negOccurences, c.id) && c.sat == 0 && contains(c.active, -v.id)) {
                    c.sat = v.id;
                } else if (contains(v.posOccurences, c.id) && c.sat == 0 && contains(c.active, v.id)) {
                    c.active.remove(v.id);
                    if (c.sat == 0 && c.active.size() == 1) {
                        propagationQueue.push(c);
                    } else if (c.active.size() == 0 && c.sat == 0) {
                        return true;
                    }
                }
            }
            break;
        }
    }
    return false;
}

void unsetVariableValue(list<variable> &variables, list<clause> &clauses, int id) {
    for (variable &v : variables) {
        if (v.id == id) {
            int value = v.value;
            v.value = -1;
            for (clause &c : clauses) {
                if (value == 1 && contains(v.posOccurences, c.id) && c.sat == v.id) {
                    c.sat = 0;
                } else if (value == 1 && contains(v.negOccurences, c.id) && !contains(c.active, -v.id) && c.sat == 0) {
                    c.active.push_back(-v.id);
                } else if (value == 0 && contains(v.negOccurences, c.id) && c.sat == v.id) {
                    c.sat = 0;
                } else if (value == 0 && contains(v.posOccurences, c.id) && !contains(c.active, v.id) && c.sat == 0) {
                    c.active.push_back(v.id);
                }
            }
            break;
        }
    }
}


bool unitPropergate(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack, queue<clause> &propergationQueue) {
    while(!propergationQueue.empty()) {
            int cId = propergationQueue.front().id;
            propergationQueue.pop();
            clause* c = getClause(clauses, cId);
            if (!c || c->sat != 0 || c->active.empty()) {
              continue;
            }
            int var = c->active.front();
            int id = std::abs(var);
            bool alreadyAssigned = false;
            for (const variable &v : variables) {
               if (v.id == id && v.value != -1) {
                   alreadyAssigned = true;
                   break;
                }
            }
            if (alreadyAssigned) continue;
            callStackTuple t = {id, 'f'};
            callStack.push(t);
            bool conflict;
            if (var > 0) {
                conflict = setOne(variables, clauses, propergationQueue, id);
            } else {
                conflict = setZero(variables, clauses, propergationQueue, id);
            }
            
            if (conflict) {
                clear(propergationQueue);
                return true;
            }
       }
    return false;
  }

bool backtrack(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack, queue<clause> &propagationQueue) {
  while(true) {
    while(!callStack.empty() && callStack.top().status == 'f') {
        callStackTuple t = callStack.top(); 
        // std::cout << "Backtracking variable " << t.id << " with status 'f'." << std::endl;
        unsetVariableValue(variables, clauses, t.id);
        callStack.pop();
    } 
    if (callStack.empty()) {
        return false; // Exhausted all branches -> UNSAT
    }
    int id = callStack.top().id;
    // std::cout << "Backtracking variable " << id << " with status 'b'." << std::endl;
    unsetVariableValue(variables, clauses, id);
    callStack.pop();
    clear(propagationQueue);
    // std::cout << "Pushing variable " << id << " with status 'f' to call stack." << std::end
    callStackTuple t2 = {id, 'f'};
    callStack.push(t2);
    // std::cout << "Variable " << v.id << " is now assigned the value 0." << std::endl;
    bool conflict = setZero(variables, clauses, propagationQueue, id);
    if(!conflict) {
        conflict = unitPropergate(clauses, variables, callStack, propagationQueue);
    }
    if(!conflict) {
        return true;
    }
    //if (conflict) {
        // std::cout << "Found an unsatisfied clause with no active variables after backtracking. Backtracking again." << std::endl;
        //return backtrack(clauses, variables, callStack, propagationQueue);
    //}
  }
}

bool tryAssign(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack, queue<clause> &propagationQueue) {
    for (variable &v : variables) {
        if (v.value == -1) {
            callStackTuple t = {v.id, 'b'};
            callStack.push(t);
            bool conflict = setOne(variables, clauses, propagationQueue, v.id);
            // std::cout << "Variable " << v.id << " is now assigned the value 1." << std::endl;
            if (conflict) {
                // std::cout << "Found an unsatisfied clause with no active variables after assigning variable " << v.id << ". Backtracking." << std::endl;
                return true;
            }
            break;
        }
    }
    return false;
  
}

string dpll(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack) {
    queue<clause> propergationQueue;
    // std::cout << "Starting DPLL algorithm." << std::endl;
    for(clause c : clauses) {
        if (c.sat == 0 && c.active.size() == 1) {
            propergationQueue.push(c);
        } else if (c.sat == 0 && c.active.empty()) {
            return "UNSAT"; 
            //std::cout << "Empty clause in input." << std::endl;
        }
        
    }
    if(unitPropergate(clauses, variables, callStack, propergationQueue)) {
        return "UNSAT";
         //std::cout << "Contradictory Unit Clauses in input." << std::endl;
    }
    
    
    while(true) {
        bool satisfiable = true;
        for (const clause &c : clauses) {
            if (c.sat == 0) {
                satisfiable = false;
                break;
            }
        }
        if (satisfiable) {
            return "SAT";
        }
        // std::cout << "Trying to assign a variable." << std::endl;
        bool conflict = tryAssign(clauses, variables, callStack, propergationQueue);
        if (!conflict) {
            // std::cout << "Unit propagating clauses." << std::endl;
            conflict = unitPropergate(clauses, variables, callStack, propergationQueue);
        }
        if (conflict) {
            // std::cout << "Found an unsatisfied clause with no active variables. Backtracking." << std::endl;
            bool sat = backtrack(clauses, variables, callStack, propergationQueue);
            if (!sat) {
                return "UNSAT";
            }
      
        }
      
      
      
        //for (variable v : variables) {
            // std::cout << "Variable " << v.id << ": value = " << v.value << std::endl;
        //}
        //for (clause c : clauses) {
            // std::cout << "Clause " << c.id << ": sat = " << c.sat << ", active = ";
            //for (int v : c.active) {
                // std::cout << v << " ";
            //}
            // std::cout << std::endl;
        //}
      
    }
 
}


int main(int argc, char *argv[]) {
    list<variable> variables;
    list<clause> clauses;
    if (argc < 2) {
        std::cout << "Please provide a CNF file as an argument." << std::endl;
        return 1;
    }
    std::ifstream cnf(argv[1]);
    if (!cnf.is_open()) {
        std::cout << "Could not open the file: " << argv[1] << std::endl;
        return 1;
    }
    std::ostringstream buffer;
    buffer << cnf.rdbuf();
    string cnfContent = buffer.str();
    cnf.close();
    vector<string> contentSplit = vector<string>();
    std::regex pattern(R"(\s+)");
    contentSplit = split(cnfContent, pattern);
    int clauseCount = 0;
    int variableCount = 0;
    int clausesStartIndex = 0;
    for (int i = 0; i < contentSplit.size(); i++) {
        
        if (contentSplit[i] == "p") {
            
            clauseCount = std::stoi(contentSplit[i + 3]);
            
            variableCount = std::stoi(contentSplit[i + 2]);
            clausesStartIndex = i + 4;  
            break;
        }
    }
    for (int i = 1; i <= variableCount; i++) {
        variable v;
        v.id = i;
        v.value = -1;
        v.posOccurences = list<int>();
        v.negOccurences = list<int>();
        variables.push_back(v);
    }
    vector<string> clauseStrings(contentSplit.begin() + clausesStartIndex, contentSplit.end());
    int j = 0;
    for (int i = 0; i < clauseCount; i++) {
        clause c;
        c.id = i + 1;
        c.sat = 0;
        c.vars = list<int>();
        c.active = list<int>();
        while (j < clauseStrings.size()) {
            int var = std::stoi(clauseStrings[j]);
            if (var == 0) {
                j++;
                break;
            }
            c.vars.push_back(var);
            c.active.push_back(var);
            for (variable &v : variables) {
                if (v.id == std::abs(var)) {
                    if (var > 0) {
                        v.posOccurences.push_back(c.id);
                    } else {
                        v.negOccurences.push_back(c.id);
                    }
                    break;
                }
            }
            j++;
        }
        clauses.push_back(c);
    }
    /*for (variable &v : variables) {
       std::cout << "Variable " << v.id << ": value = " << v.value << ", posOccurences = ";
        for (int c : v.posOccurences) {
            std::cout << c << " ";
        }
        std::cout << ", negOccurences = ";
        for (int c : v.negOccurences) {
            std::cout << c << " ";
        }
        std::cout << std::endl;
    }
    for (clause &c : clauses) {
        std::cout << "Clause " << c.id << ": sat = " << c.sat << ", vars = ";
        for (int v : c.vars) {
            std::cout << v << " ";
        }
        std::cout << ", active = ";
        for (int v : c.active) {
            std::cout << v << " ";
        }
        std::cout << std::endl;
    }*/
    stack<callStackTuple> callStack;
    string result = dpll(clauses, variables, callStack);
    if (result == "UNSAT") {
        std::cout << "UNSAT" << std::endl;
    } else {
        
        list<int> assignments = list<int>();
        for (variable v : variables) {
            if (v.value == 0) {
                assignments.push_back(-v.id);
            } else {
                assignments.push_back(v.id);
            }
        }
        std::cout << "SAT" << '\n';
        for (int a : assignments) {
            std::cout << a << " ";
        }
        std::cout << std::endl;
    }
    return 0;
}